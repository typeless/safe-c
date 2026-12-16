#!/bin/bash
set -u
here=$(cd "$(dirname "$0")" && pwd)
clang=${CLANG:-$here/../../build.noindex/bin/clang}
sdk=$(xcrun --show-sdk-path)
work=$(mktemp -d)
echo "work $work"
first=${1:-1}
last=${2:-2000}
programs=0
findings=0
gained_total=0
for s in $(seq "$first" "$last"); do
  python3 -I "$here/alias-fuzz-gen.py" "$s" A > "$work/A$s.c"
  python3 -I "$here/alias-fuzz-gen.py" "$s" B > "$work/B$s.c"
  out=$("$clang" -fsafe-c -isysroot "$sdk" -w -fsyntax-only -ferror-limit=0 \
    -mllvm -safe-c-ownership=false -mllvm -safe-c-core-compare=true \
    "$work/A$s.c" 2>&1)
  status=$?
  if [ $status -gt 1 ]; then
    echo "seed $s crash status $status"
    findings=$((findings + 1))
    continue
  fi
  if ! /usr/bin/clang -isysroot "$sdk" -w -O0 -fsanitize=address \
      -o "$work/B$s" "$work/B$s.c" 2>/dev/null; then
    echo "seed $s reference build failed"
    continue
  fi
  oob=$("$work/B$s" | tail -1)
  programs=$((programs + 1))
  while read -r k; do
    [ -z "$k" ] && continue
    gained_total=$((gained_total + 1))
    if [ $(( (oob >> k) & 1 )) -eq 1 ]; then
      echo "seed $s finding: gained a$k at a site that ran out of bounds"
      findings=$((findings + 1))
    fi
  done < <(echo "$out" | grep "^compare gained" | sed -nE "s/.*'S\(([0-9]+), .*/\1/p")
done
echo "programs $programs gained $gained_total findings $findings"
