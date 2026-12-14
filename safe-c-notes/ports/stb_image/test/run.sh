#!/bin/bash
# Checks the port against the pristine stb_image (orig/): run.sh [cases]
# (default 5000), or run.sh bench.
#   1. every valid image in test/images, every API and channel count, also
#      flipped: the same results, sizes and pixels as the original
#   2. cases mutated from those images (test/diff.c): each gives the same
#      result as the original (pixels and failure reason included), or stops
#      the port with a Safe C trap ("panicked", SIGTRAP) where the original,
#      built with ASan, reports a memory error on the same input
#   3. (CONFIG=safec) the CVEs in test/cve.sh
# CONFIG picks how the port is built: safec (the default), system
# (/usr/bin/clang, the marks compiled away) or asan (ASan). SAFEC is the
# Safe C compiler, SEED the fuzz seed (default 1).
set -e
here=$(cd "$(dirname "$0")/.." && pwd); cd "$here"
export SDKROOT=${SDKROOT:-$(xcrun --show-sdk-path)}
config=${CONFIG:-safec}
link=/usr/bin/clang
# (ASan alone: stb_image overflows signed ints on corrupt input, upstream too, e.g.
# in its IDCT; UBSan stops on that, and it is not a memory error)
asan="/usr/bin/clang -fsanitize=address -fno-omit-frame-pointer"
case $config in
  safec) port="${SAFEC:-$here/../../../build.noindex/bin/clang} -fsafe-c -fsafe-c-bounds=runtime" ;;
  system) port=/usr/bin/clang ;;
  asan) port=$asan; link=$asan ;;
  *) echo "CONFIG: safec, system or asan"; exit 2 ;;
esac
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
# Image sizes are capped (both builds) so that a mutated header cannot ask
# for gigabytes; the valid images are far below it.
cap=-DSTBI_MAX_DIMENSIONS=4096
w="-O2 -w -Wno-nullability-completeness $cap"
# shellcheck disable=SC2086
$port $w -include safe-c/stb_image.c.h -c stb_image.c -o "$out/port.o"
# shellcheck disable=SC2086
/usr/bin/clang $w -c test/orig.c -o "$out/orig.o"
# shellcheck disable=SC2086
$link $w test/diff.c "$out/port.o" "$out/orig.o" -o "$out/diff"
if [ "${1:-}" = bench ]; then
  # the original as built for the tests (no SIMD), and as stb_image builds by default (NEON on arm64)
  # shellcheck disable=SC2086
  /usr/bin/clang $w -DORIG_SIMD -c test/orig.c -o "$out/orig-simd.o"
  # shellcheck disable=SC2086
  /usr/bin/clang $w test/diff.c "$out/port.o" "$out/orig-simd.o" -o "$out/diff-simd"
  for kind in png jpg bmp gif; do
    echo "$kind, against the original without SIMD: $("$out/diff" bench test/images/$kind-*)"
  done
  echo "all, against the original without SIMD: $("$out/diff" bench test/images/*)"
  echo "all, against the original with NEON: $("$out/diff-simd" bench test/images/*)"
  "$out/diff-simd" check test/images/* | sed 's/^/with NEON: /'
  exit
fi

# 1. valid images
"$out/diff" check test/images/*

# 2. mutated images. The judge is the original alone, with ASan.
# shellcheck disable=SC2086
$asan $w -c test/orig.c -o "$out/orig-asan.o"
# shellcheck disable=SC2086
$asan $w -include safe-c/stb_image.c.h -c stb_image.c -o "$out/port-asan.o"
# shellcheck disable=SC2086
$asan $w test/diff.c "$out/port-asan.o" "$out/orig-asan.o" -o "$out/judge"
n=${1:-5000}; seed=${SEED:-1}; start=0; traps=0
while :; do
  s=0; "$out/diff" fuzz "$seed" "$n" "$start" test/images >"$out/fuzz.out" 2>"$out/fuzz.err" || s=$?
  [ $s = 0 ] && break
  i=$(grep '^case ' "$out/fuzz.err" | tail -1 | cut -d' ' -f2)
  if [ $s = 133 ] && [ "$config" = safec ] && grep -q panicked "$out/fuzz.err"; then
    "$out/diff" dump "$seed" "$i" test/images "$out/case"
    (cd "$out" && ./judge one orig case) >"$out/judge.err" 2>&1 || true
    if ! grep -q 'ERROR: AddressSanitizer' "$out/judge.err"; then
      echo "case $i (seed $seed): the port stopped, and ASan finds nothing in the original:"
      grep -v '^case ' "$out/fuzz.err" | head -5
      exit 1
    fi
    cp "$out/case" "$out/trap-$i" # (kept for a look while the script runs)
    traps=$((traps + 1))
    start=$((i + 1))
    continue
  fi
  echo "case $i (seed $seed): exit $s"; grep -v '^case ' "$out/fuzz.err" | tail -5
  exit 1
done
echo "$n mutated images (seed $seed): the same as the original, except $traps stopped by Safe C where ASan finds a memory error in the original"

# 3. CVEs (the port under Safe C only: the other builds have no checks)
if [ "$config" = safec ]; then
  SAFEC="${SAFEC:-$here/../../../build.noindex/bin/clang}" bash test/cve.sh
fi
