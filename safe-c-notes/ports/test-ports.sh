#!/bin/bash
# Builds and runs each port's tests under Safe C (ownership off: not ported to it yet), the system clang, and ASan+UBSan. Prints one line per
# configuration; exits non-zero if any test fails or does not build.
set -u
here=$(cd "$(dirname "$0")" && pwd)
safec=${SAFEC:-$here/../../build.noindex/bin/clang}
sdk=$(xcrun --show-sdk-path 2>/dev/null)
out=$(mktemp -d)
fail=0
# The vendored safec.h copies (for compilers without Safe C) must match the
# real one, or the non-Safe-C builds test a different header.
# Every copy, by glob: a list by hand missed heatshrink, lwrb and minmea (stale until 2026-11-27).
for copy in "$here"/*/safec.h "$here"/../../safe-c-std/safec.h; do
  cmp -s "$copy" "$here/../../clang/lib/Headers/safec.h" ||
    { echo "stale: $copy (cp clang/lib/Headers/safec.h there)"; fail=1; }
done
# cJSON's circular-reference test recurses 10000 deep on purpose; ASan's
# larger frames need more than the default 8 MB stack.
ulimit -s 65520
# cJSON.c under ownership (its tests include a test framework, so they run without).
"$safec" -fsafe-c -w ${sdk:+-isysroot "$sdk"} -fsyntax-only -include "$here/cjson/safe-c/cJSON.c.h" "$here/cjson/cJSON.c" || { echo "cJSON.c: ownership errors"; fail=1; }
"$safec" -fsafe-c -w ${sdk:+-isysroot "$sdk"} -fsyntax-only -include "$here/parson/safe-c/parson.c.h" "$here/parson/parson.c" || { echo "parson.c: ownership errors"; fail=1; }
"$safec" -fsafe-c -w ${sdk:+-isysroot "$sdk"} -fsyntax-only "$here/stb_image/stb_image.c" || { echo "stb_image.c: ownership errors"; fail=1; }
# heatshrink and minmea build with proven bounds (no checks at run time);
# each run.sh tests that build against the original.
for f in heatshrink_decoder heatshrink_encoder; do
  "$safec" -fsafe-c -fsafe-c-bounds=proven -w ${sdk:+-isysroot "$sdk"} -fsyntax-only -I"$here/heatshrink" "$here/heatshrink/$f.c" || { echo "$f.c: static bounds errors"; fail=1; }
done
r=$(SAFEC="$safec" bash "$here/heatshrink/run.sh" 100 2>&1) && echo "$r" || { echo "heatshrink: FAILED $r"; fail=1; }
"$safec" -fsafe-c -fsafe-c-bounds=proven -w ${sdk:+-isysroot "$sdk"} -fsyntax-only -I"$here/minmea" "$here/minmea/minmea.c" || { echo "minmea.c: static bounds errors"; fail=1; }
r=$(SAFEC="$safec" bash "$here/minmea/run.sh" 2000 2>&1) && echo "$r" || { echo "minmea: FAILED $r"; fail=1; }
for t in "$here"/../../safe-c-std/tests/*.c "$here"/../../safe-c-std/programs/*.c; do
  "$safec" -fsafe-c -w ${sdk:+-isysroot "$sdk"} -fsyntax-only "$t" || { echo "$t: ownership errors"; fail=1; }
done
# Unity (the test framework) is not ported code: build it once, unchecked.
/usr/bin/clang -c -o "$out/unity.o" "$here/cjson/tests/unity/src/unity.c" || exit 1
/usr/bin/clang -fsanitize=address,undefined -c -o "$out/unity-asan.o" \
  "$here/cjson/tests/unity/src/unity.c" || exit 1

configs=(
  "safec|$safec -fsafe-c -mllvm -safe-c-ownership=false ${sdk:+-isysroot $sdk}"
  "system|/usr/bin/clang"
  "asan|/usr/bin/clang -fsanitize=address,undefined -fno-sanitize-recover=all"
)

run() { # name, compiler command, sources...
  local name=$1 cc=$2; shift 2
  local pass=0 total=0
  for t in "$@"; do
    total=$((total + 1))
    local exe=$out/$name-$(basename "$t" .c)
    # shellcheck disable=SC2086
    if $cc -I"$port" -I"$port/tests" -I"$port/test" -I"$port/tests/unity/src" -o "$exe" $lib "$t" 2>"$exe.log" && (cd "$(dirname "$t")" && perl -e 'alarm 60; exec @ARGV' "$exe" </dev/null >"$exe.out" 2>&1); then
      pass=$((pass + 1))
    else
      echo "  FAIL $name $(basename "$t"): $exe.log"
    fi
  done
  echo "$label $name: $pass/$total"
  [ "$pass" = "$total" ] && [ "$total" -gt 0 ] || fail=1
}

# inih's tests print what the handler saw. Each build must exit 0 and print
# exactly upstream's checked-in baseline; inih/tests/unittest.sh lists the same
# builds (it regenerates the baselines, this compares against them).
run_inih() { # name, compiler command
  local name=$1 cc=$2 port=$here/inih pass=0 total=0 base src flags
  while read -r base src flags; do
    total=$((total + 1))
    local exe=$out/$name-inih-$base
    local lib=$port/ini.c
    if [ "$name" = safec ]; then # ini.c.h describes ini.c alone
      lib=$exe.o
      # shellcheck disable=SC2086
      $cc $flags -include "$port/safe-c/ini.c.h" -c -o "$lib" "$port/ini.c" 2>"$exe.log"
    fi
    # shellcheck disable=SC2086
    if $cc $flags -o "$exe" "$lib" "$port/tests/$src" 2>>"$exe.log" &&
      (cd "$port/tests" && perl -e 'alarm 60; exec @ARGV' "$exe" </dev/null >"$exe.out" 2>&1) &&
      cmp -s "$port/tests/baseline_$base.txt" "$exe.out"; then
      pass=$((pass + 1))
    else
      echo "  FAIL $name inih $base: $exe.log $exe.out"
    fi
  done <<'EOF'
multi unittest.c
multi_max_line unittest.c -DINI_MAX_LINE=20
single unittest.c -DINI_ALLOW_MULTILINE=0
disallow_inline_comments unittest.c -DINI_ALLOW_INLINE_COMMENTS=0
stop_on_first_error unittest.c -DINI_STOP_ON_FIRST_ERROR=1
handler_lineno unittest.c -DINI_HANDLER_LINENO=1
string unittest_string.c -DINI_MAX_LINE=20
heap unittest.c -DINI_USE_STACK=0
heap_max_line unittest.c -DINI_USE_STACK=0 -DINI_MAX_LINE=20 -DINI_INITIAL_ALLOC=20
heap_realloc unittest.c -DINI_USE_STACK=0 -DINI_ALLOW_REALLOC=1 -DINI_INITIAL_ALLOC=5
heap_realloc_max_line unittest.c -DINI_USE_STACK=0 -DINI_MAX_LINE=20 -DINI_ALLOW_REALLOC=1 -DINI_INITIAL_ALLOC=5
heap_string unittest_string.c -DINI_USE_STACK=0 -DINI_MAX_LINE=20 -DINI_INITIAL_ALLOC=20
call_handler_on_new_section unittest.c -DINI_CALL_HANDLER_ON_NEW_SECTION=1
allow_no_value unittest.c -DINI_ALLOW_NO_VALUE=1
alloc unittest_alloc.c -DINI_CUSTOM_ALLOCATOR=1 -DINI_USE_STACK=0 -DINI_ALLOW_REALLOC=1 -DINI_INITIAL_ALLOC=12
file_error unittest_file_error.c
EOF
  echo "inih $name: $pass/$total"
  [ "$pass" = "$total" ] && [ "$total" -gt 0 ] || fail=1
}

# zlib and stb_image (below) take most of the time and share no files, so each configuration of each runs in the
# background from here.
start() { # port, cases
  local spec name
  for spec in "${configs[@]}"; do
    name=${spec%%|*}
    { CONFIG=$name SAFEC="$safec" bash "$here/$1/test/run.sh" "$2" >"$out/$1-$name.txt" 2>&1; echo $? >"$out/$1-$name.exit"; } &
  done
}
finish() { # port, configuration: waits, prints what it printed; fails if it failed
  while [ ! -s "$out/$1-$2.exit" ]; do
    [ -n "$(jobs -rp)" ] || [ -s "$out/$1-$2.exit" ] || return 1 # killed before it could say
    sleep 0.1
  done
  cat "$out/$1-$2.txt"; [ "$(cat "$out/$1-$2.exit")" = 0 ]
}
start zlib 5000
start stb_image 3000
for spec in "${configs[@]}"; do
  name=${spec%%|*}; cc=${spec#*|}
  # cJSON_Utils is not ported, so its three tests are left out; unity_setup.c
  # is a helper, not a test.
  port=$here/cjson; label=cjson
  # The tests #include cJSON.c themselves.
  lib=$out/unity.o; [ "$name" = asan ] && lib=$out/unity-asan.o
  [ "$name" = safec ] && lib="-include $port/safe-c/cJSON.c.h $lib"
  run "$name" "$cc" $(ls "$port"/tests/*.c | grep -vE 'utils_tests|json_patch|unity_setup')
  port=$here/jsmn; label=jsmn; lib=
  run "$name" "${cc/-mllvm -safe-c-ownership=false /}" "$port"/test/tests.c # ownership on
  # test.c reads lz4.c and lz4.h from its own directory. Under Safe C, lz4.c
  # is built with proven bounds: an access it cannot prove fails the build.
  port=$here/lz4; label=lz4; lib=$port/lz4.c
  if [ "$name" = safec ]; then
    lib=$out/lz4-static.o
    # shellcheck disable=SC2086
    $cc -fsafe-c-bounds=proven -c -o "$lib" "$port/lz4.c" 2>"$out/lz4-static.log" ||
      { echo "  FAIL lz4 static build: $out/lz4-static.log"; fail=1; }
  fi
  run "$name" "$cc" "$port"/test.c
  run_inih "$name" "${cc/-mllvm -safe-c-ownership=false /}" # ownership on
  # tests.c runs every suite in one program and exits 1 if any check failed. The
  # second build puts every key in one hash chain, as upstream's Makefile does.
  # It reads tests/ and leaves two files there (it removes them by the wrong name).
  port=$here/parson
  for label in parson parson-collisions; do
    flags=-DTESTS_MAIN; lib=$port/parson.c
    [ $label = parson-collisions ] && flags="$flags -DPARSON_FORCE_HASH_COLLISIONS"
    if [ "$name" = safec ]; then # parson.c.h describes parson.c alone
      lib=$out/$label.o
      # shellcheck disable=SC2086
      $cc $flags -include "$port/safe-c/parson.c.h" -c -o "$lib" "$port/parson.c" 2>"$out/$label.log" ||
        { echo "  FAIL $label build: $out/$label.log"; fail=1; }
    fi
    lib="$flags $lib"
    run "$name" "$cc" "$port"/tests.c
  done
  rm -f "$port"/tests/*_serialized*.txt
  port=$here/../../safe-c-std; label=std; lib=
  run "$name" "$cc" "$port"/tests/*.c
done
# puff: the Safe C build against the original (orig/) and zlib, on streams from
# zlib, cut short and with bits flipped.
r=; "$safec" -fsafe-c ${sdk:+-isysroot "$sdk"} -O2 -include "$here/puff/safe-c/puff.c.h" -c -o "$out/puff-safe.o" "$here/puff/puff.c" &&
  /usr/bin/clang -O2 -Dpuff=orig_puff -c -o "$out/puff-orig.o" "$here/puff/orig/puff.c" &&
  /usr/bin/clang -O2 -o "$out/puff-diff" "$here/puff/test/diff.c" "$out/puff-safe.o" "$out/puff-orig.o" -lz &&
  r=$("$out/puff-diff" 20000 1) && echo "puff: $r" || { echo "puff: FAILED $r"; fail=1; }
# zlib: the port's inflate (inflate.c, inftrees.c, inffast.c) and deflate
# (deflate.c, trees.c) against stock zlib in orig/: streams from zlib, round
# trips, the rest of the API, CVE-2022-37434 (test/cve.c). Once per
# configuration: under Safe C, and the same sources with the system clang and
# with ASan+UBSan.
for spec in "${configs[@]}"; do
  name=${spec%%|*}
  r=$(finish zlib "$name") &&
    echo "$r" | sed "s/^/zlib $name: /" || { echo "zlib $name: FAILED"; echo "$r" | tail -5; fail=1; }
done
# stb_image: PNG, JPEG, BMP and GIF decoding against the pristine copy in
# orig/: valid images, mutated ones (a trap must be where ASan finds a memory
# error in the original), and the CVEs (test/cve.sh). Once per configuration.
for spec in "${configs[@]}"; do
  name=${spec%%|*}
  r=$(finish stb_image "$name") &&
    echo "$r" | grep -v "^CVE-\|^   " | sed "s/^/stb_image $name: /" || { echo "stb_image $name: FAILED"; echo "$r" | tail -5; fail=1; }
done
exit $fail
