#!/bin/bash
# The types gate: every program in tests/ builds with safecc's flags against the
# system's own, unmodified library header and links with the library. A program
# whose first line starts with "// stops:" must stop at a Safe C check; every other
# one must run and exit 0. Libraries missing on this machine are skipped by name.
#   bash safe-c-types/check.sh        (SAFEC= the compiler, default build.noindex/bin/clang)
H=$(cd "$(dirname "$0")" && pwd); R=$(dirname "$H")
. "$R/clang/utils/safe-c/trapped.sh"
CC=${SAFEC:-$R/build.noindex/bin/clang}
SDK=$( [ "$(uname)" = Darwin ] && echo "-isysroot $(xcrun --show-sdk-path)")
T=$(mktemp -d); bad=0; n=0; skipped=0
for f in "$H"/tests/*.c; do
  lib=$(basename "$f" .c); lib=${lib%%_*}
  # The library's own headers go in as system headers (-isystem), as they
  # would be once installed, so only the types file's declarations count.
  F=; case $lib in
    zlib) L=-lz ;;
    avcodec) P="libavcodec libavutil" ;;
    avformat) P="libavformat libavcodec libavutil" ;;
    *) P=lib$lib ;;
  esac
  if [ "$lib" != zlib ]; then
    if ! pkg-config --exists $P 2>/dev/null; then
      echo "skip $(basename "$f"): $P not installed"; skipped=$((skipped + 1)); continue
    fi
    F=$(pkg-config --cflags $P | sed 's/-I/-isystem /g'); L=$(pkg-config --libs $P)
  fi
  n=$((n + 1)); exe=$T/$(basename "$f" .c)
  if ! "$CC" -fsafe-c -fsafe-c-bounds=runtime $SDK -I "$H" $F "$f" $L -o "$exe" 2>"$exe.build"; then
    echo "FAIL $(basename "$f"): does not build"; sed 's/^/  /' "$exe.build" | head -5; bad=1; continue
  fi
  "$exe" >"$exe.out" 2>"$exe.err"; st=$?
  if head -1 "$f" | grep -q '^// stops:'; then
    trapped $st "$exe.err" || { echo "FAIL $(basename "$f"): exit $st, wanted a Safe C stop"; bad=1; }
  else
    [ $st = 0 ] || { echo "FAIL $(basename "$f"): exit $st"; cat "$exe.err" | head -3; bad=1; }
  fi
done
for h in $(find "$H" -name '*.h' | sort); do
  grep -qE '^#pragma once|^#ifndef SAFEC_TYPES_' "$h" ||
    { echo "FAIL ${h#$H/}: no '#pragma once' or SAFEC_TYPES_ guard, so a second include restates it"; bad=1; }
done
# A glob that matches nothing would check nothing.
[ $((n + skipped)) -ge 5 ] && [ $n -ge 3 ] || { echo "only $n programs run, $skipped skipped, of 5 (zlib alone has 3)"; bad=1; }
echo "types: $n programs, $skipped skipped"
exit $bad
