#!/bin/bash
R=$(cd "$(dirname "$0")" && pwd); C=${CLANG:-$R/../../build.noindex/bin/clang}; SDK=$(xcrun --show-sdk-path)
[ -x "$C" ] || { echo "census: no compiler at $C" >&2; exit 1; }
for f in cjson/cJSON.c heatshrink/heatshrink_decoder.c heatshrink/heatshrink_encoder.c inih/ini.c lwrb/lwrb.c lz4/lz4.c minmea/minmea.c parson/parson.c puff/puff.c stb_image/stb_image.c; do
  types=(); t="$R/$(dirname $f)/safe-c/$(basename $f).h"; [ -f "$t" ] && types=(-include "$t")
  out=$("$C" -fsafe-c -mllvm -safe-c-ownership=false -isysroot "$SDK" -I"$R/$(dirname $f)" -w -fsyntax-only -ferror-limit=0 "${types[@]}" "$R/$f" 2>&1 </dev/null)
  echo "$f unproven=$(grep -c 'error: Safe C cannot prove' <<<"$out") other=$(grep 'error:' <<<"$out" | grep -vc 'Safe C cannot prove')"
done
