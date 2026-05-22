#!/usr/bin/env bash
set -euo pipefail

out_dir="${1:-build/literature_sources}"
mkdir -p "$out_dir"

fetch() {
  local url="$1"
  local out="$2"
  curl -L --fail --retry 2 --output "$out_dir/$out" "$url"
}

fetch "https://erich-friedman.github.io/papers/squares/squares.html" \
  "friedman_squares.html"
fetch "https://erich-friedman.github.io/papers/squares.pdf" \
  "friedman_2009_squares_survey.pdf"
fetch "https://www.combinatorics.org/ojs/index.php/eljc/article/download/v9i1r14/pdf/" \
  "kearney_shiu_2002_efficient_packing.pdf"
fetch "https://eudml.org/doc/122003" \
  "kearney_shiu_2002_efficient_packing.html"
fetch "https://www.combinatorics.org/ojs/index.php/eljc/article/download/v10i1r8/pdf/" \
  "stromquist_2003_packing_10_11.pdf"
fetch "https://www.combinatorics.org/ojs/index.php/eljc/article/download/v12i1r37/pdf" \
  "nagamochi_2005_packing_rectangle.pdf"
fetch "https://link.springer.com/article/10.1007/s00454-004-1129-z" \
  "gensane_ryckelynck_2005_springer.html"
fetch "https://dblp.org/rec/journals/dcg/GensaneR05.html" \
  "gensane_ryckelynck_2005_dblp.html"

if command -v pdftotext >/dev/null 2>&1; then
  for pdf in "$out_dir"/*.pdf; do
    pdftotext "$pdf" "${pdf%.pdf}.txt"
  done
fi
