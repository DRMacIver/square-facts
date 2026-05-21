#!/bin/sh
set -eu

if [ "$#" -ne 2 ]; then
  echo "usage: $0 MAIN.tex BUILD_DIR" >&2
  exit 2
fi

main=$1
build_dir=$2
job=$(basename "$main" .tex)
log="$build_dir/$job.log"

: "${PDFLATEX:=pdflatex}"

if ! command -v "$PDFLATEX" >/dev/null 2>&1; then
  echo "pdflatex not found. Install a TeX distribution, or run with PDFLATEX=/path/to/pdflatex." >&2
  echo "On macOS TeX Live/MacTeX installations, /Library/TeX/texbin/pdflatex is the usual path." >&2
  exit 127
fi

mkdir -p "$build_dir"

run=1
max_runs=6
while [ "$run" -le "$max_runs" ]; do
  "$PDFLATEX" -halt-on-error -interaction=nonstopmode -file-line-error \
    -output-directory="$build_dir" "$main"

  if [ ! -f "$log" ]; then
    echo "expected LaTeX log was not produced: $log" >&2
    exit 1
  fi

  if ! grep -Eq \
    "Rerun to get cross-references right|Rerun to get outlines right|Label\\(s\\) may have changed|No file .*\\.toc|Reference .* undefined|There were undefined references" \
    "$log"; then
    break
  fi

  run=$((run + 1))
done

if [ "$run" -gt "$max_runs" ]; then
  echo "LaTeX still requested reruns after $max_runs passes" >&2
  exit 1
fi

pdf="$build_dir/$job.pdf"
if [ ! -f "$pdf" ]; then
  echo "expected PDF was not produced: $pdf" >&2
  exit 1
fi

echo "Wrote $pdf"
