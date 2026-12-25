#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export SOURCE_DATE_EPOCH=1797984000
mkdir -p build/en build/zh
entries=()
trap 'for entry in "${entries[@]}"; do rm -f -- "$entry"; done' EXIT
for lang in en zh; do
  entry=".srr-$lang-entry-$$.tex"
  (set -C; cat "$lang/manuscript.tex" > "$entry")
  entries+=("$entry")
  stem="${entry%.tex}"
  tectonic -X compile --keep-logs --keep-intermediates --outdir "build/$lang" "$entry" > "build/$lang/build.log" 2>&1 || { cat "build/$lang/build.log"; exit 1; }
  for ext in pdf aux log blg; do
    cp "build/$lang/$stem.$ext" "build/$lang/manuscript.$ext"
  done
done
python3 compare_editions.py build/en/manuscript.aux build/zh/manuscript.aux
