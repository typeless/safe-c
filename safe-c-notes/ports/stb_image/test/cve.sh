#!/bin/bash
# CVEs of stb_image (test/cve/ holds the reproducers from the reports).
#   1. Each reproducer, as its report calls the library: the pristine copy
#      (with ASan) and the port (Safe C) both reject or decode it the same
#      way, with no memory error. The fixes are upstream, and the port kept them.
#   2. The same bug put back (the fix taken out, or the bug's pattern written
#      in) into a copy of the pristine stb_image and a copy of the port: ASan
#      reports a memory error in the original, and Safe C stops the port with a
#      trap, or does not compile it.
# Run from run.sh (CONFIG=safec); SAFEC is the Safe C compiler.
set -e
here=$(cd "$(dirname "$0")/.." && pwd); cd "$here"
export SDKROOT=${SDKROOT:-$(xcrun --show-sdk-path)}
safec="${SAFEC:-$here/../../../build.noindex/bin/clang} -fsafe-c -fsafe-c-bounds=runtime"
asan="/usr/bin/clang -fsanitize=address -fno-omit-frame-pointer -O1 -g -w -Wno-nullability-completeness"
export ASAN_OPTIONS=detect_leaks=0
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
fail=0; repro=0; asan_n=0; traps=0; rejects=0; mutants=0

# build NAME HEADER: the cve driver around HEADER's stb_image, with ASan
build_orig() { $asan -DSTB_H="\"$2\"" -c test/impl.c -o "$out/$1.o" && $asan test/cve.c "$out/$1.o" -o "$out/$1"; }
# build_port NAME DIR: the cve driver around the port in DIR, under Safe C
build_port() {
  $safec -O2 -w -include "$2/safe-c/stb_image.c.h" -c "$2/stb_image.c" -o "$out/$1.o" 2>"$out/$1.log" &&
    /usr/bin/clang -O2 -w test/cve.c "$out/$1.o" -o "$out/$1"
}
outcome() { # BIN ARGS...: one line saying what happened
  local r s=0
  r=$("$@" 2>&1) || s=$?
  if echo "$r" | grep -q 'ERROR: AddressSanitizer'; then
    echo "ASan: $(echo "$r" | grep -m1 -o 'AddressSanitizer: [a-z -]*' | cut -d' ' -f2- | sed 's/ on.*//') in $(echo "$r" | grep -m1 -o '#[0-9] 0x[0-9a-f]* in stbi__[a-z_0-9]*' | sed 's/.* in //')"
  elif [ $s = 133 ] && echo "$r" | grep -q panicked; then
    echo "Safe C trap: $(echo "$r" | grep -m1 -o 'panicked in [^ ]*' | cut -d' ' -f3 | tr -d "':")"
  elif [ $s != 0 ]; then
    echo "exit $s: $(echo "$r" | tail -1)"
  else
    echo "$r"
  fi
}

build_orig orig "../orig/stb_image.h"
build_port port .

# 1. the reproducers, as reported
while read -r cve file mode args; do
  o=$(outcome "$out/orig" $mode "test/cve/$file" $args)
  p=$(outcome "$out/port" $mode "test/cve/$file" $args)
  printf '%-15s original: %-35s port: %s\n' "$cve" "$o" "$p"
  if [ "$o" != "$p" ] || echo "$o" | grep -q 'ASan\|trap\|exit'; then echo "  FAIL: $cve"; fail=1; fi
  repro=$((repro + 1))
done <<'EOF'
CVE-2021-28021 cve-2021-28021.jpg load 0
CVE-2022-28041 cve-2022-28041.jpg load 0
CVE-2022-28041 cve-2022-28041-b.jpg load 0
CVE-2022-28042 cve-2022-28042.jpg load 0
CVE-2023-45661 cve-2023-45661.gif gif 4 0
CVE-2023-45662 cve-2023-45662.gif gif 2 0 flip
CVE-2023-45664 cve-2023-45664.gif gif 4 0
CVE-2023-45666 cve-2023-45666.gif gif 4 1
CVE-2023-45667 cve-2023-45667.gif gif 4 0 flip
EOF

# 2. the bug put back. mutate NAME FILE PERL: a copy of FILE in $out/NAME with
# PERL applied, which must change it (a mutant that no longer applies fails)
mutate() {
  mkdir -p "$out/$1"
  cp stb_image.c safec.h "$out/$1/"
  mkdir -p "$out/$1/safe-c" && cp safe-c/stb_image.c.h "$out/$1/safe-c/"
  cp "$2" "$out/$1/stb_image.h"
  perl -0pi -e "$3" "$out/$1/stb_image.h"
  if cmp -s "$2" "$out/$1/stb_image.h"; then echo "  FAIL: mutant $1 no longer applies"; fail=1; return 1; fi
}
# check CVE WHAT ORIG_PERL PORT_PERL EXPECT_PORT ARGS...: EXPECT_PORT is trap or reject
check() {
  local cve=$1 what=$2 op=$3 pp=$4 expect=$5 o p; shift 5
  mutate "o$cve" orig/stb_image.h "$op" || return 0
  mutate "p$cve" stb_image.h "$pp" || return 0
  build_orig "o$cve.bin" "$out/o$cve/stb_image.h"
  o=$(outcome "$out/o$cve.bin" "$@")
  if build_port "p$cve.bin" "$out/p$cve"; then
    p=$(outcome "$out/p$cve.bin" "$@")
  else
    p="does not compile: $(grep -m1 'error:' "$out/p$cve.bin.log" | sed 's/.*error: //' | cut -c1-90)"
  fi
  printf '%-15s %s\n   original: %s\n   port:     %s\n' "$cve" "$what" "$o" "$p"
  mutants=$((mutants + 1))
  echo "$o" | grep -q '^ASan' && asan_n=$((asan_n + 1))
  echo "$p" | grep -q '^Safe C trap' && traps=$((traps + 1))
  echo "$p" | grep -q '^does not compile' && rejects=$((rejects + 1))
  # trap-blind: the write stays inside one struct, where ASan cannot see it
  [ "$expect" = trap-blind ] || echo "$o" | grep -q '^ASan' || { echo "  FAIL: ASan finds nothing in the original"; fail=1; }
  case $expect in
    trap|trap-blind) echo "$p" | grep -q '^Safe C trap' || { echo "  FAIL: the port is not stopped"; fail=1; } ;;
    reject) echo "$p" | grep -q '^does not compile' || { echo "  FAIL: the port compiles"; fail=1; } ;;
  esac
}

check CVE-2021-28021 "DC code over 15 accepted (the 't > 15' test taken out)" \
  's/if \(t < 0 \|\| t > 15\) return stbi__err\("bad huffman code","Corrupt JPEG"\);/if (t < 0) return stbi__err("bad huffman code","Corrupt JPEG");/' \
  's/if \(t < 0 \|\| t > 15\) return stbi__err\("bad huffman code","Corrupt JPEG"\);/if (t < 0) return stbi__err("bad huffman code","Corrupt JPEG");/' \
  trap load test/cve/cve-2021-28021.jpg 0
check CVE-2022-28042 "Huffman size list past 256 codes (both length tests taken out)" \
  's/if\(k >= 257\) return stbi__err\("bad size list","Corrupt JPEG"\);//; s/if\(n > 256\) return stbi__err\("bad DHT header","Corrupt JPEG"\);//' \
  's/if\(k >= 257\) return stbi__err\("bad size list","Corrupt JPEG"\);//; s/if\(n > 256\) return stbi__err\("bad DHT header","Corrupt JPEG"\);//' \
  trap-blind load test/cve/cve-2022-28042.jpg 0
check CVE-2023-45661 "the frame to restore taken two frames back, before the buffer (stb_image 2.28's two_back)" \
  's/saved_pixels = \(stbi_uc \*\) \(frame \+ 1\);/saved_pixels = (stbi_uc *) (frame + 1) - 2 * stride;/' \
  's/saved_offset = layers \* stride;/saved_offset = (layers - 2) * stride;/; s/\(saved_offset >= 0 && frames\) \? frames \+ saved_offset : NULL/frames ? frames + saved_offset : NULL/' \
  trap gif test/images/gif-anim.gif 4
check CVE-2023-45662 "frames flipped with the wrong bytes per pixel" \
  's/stbi__vertical_flip\(out \+ i\*stride, g->w, g->h, 4\);/stbi__vertical_flip(out + i*stride, g->w, g->h, 8);/' \
  's/stbi__vertical_flip\(frames \+ i\*stride, g->w, g->h, 4\);/stbi__vertical_flip(frames + i*stride, g->w, g->h, 8);/' \
  trap gif test/images/gif-anim.gif 4 0 flip
check CVE-2023-45664 "the decode buffer freed twice (45664 and 45666 are double frees in this function)" \
  's/   \/\/ free temp decode buffer\n   STBI_FREE\(g->out\);/   STBI_FREE(g->out); STBI_FREE(g->out);/' \
  's/   \/\/ free temp decode buffer\n   STBI_FREE\(_Take\(g->out\)\);/   STBI_FREE(g->out); STBI_FREE(g->out);/' \
  reject gif test/images/gif-static.gif 4

[ $fail = 0 ] && echo "CVEs: $repro reproducers decode or fail the same in both, with no memory error; $mutants bugs put back: ASan sees $asan_n in the original, Safe C traps on $traps and rejects $rejects at compile time" || { echo "CVEs: FAILED"; exit 1; }
