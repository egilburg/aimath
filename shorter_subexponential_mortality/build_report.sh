#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
export SOURCE_DATE_EPOCH=1797724800
export FORCE_SOURCE_DATE=1
build_dir=$(mktemp -d)
trap 'rmdir "$build_dir" 2>/dev/null || true' EXIT
for pass in 1 2; do
  pdflatex -halt-on-error -interaction=nonstopmode -output-directory="$build_dir" shorter_subexponential_mortality.tex
done
mv "$build_dir/shorter_subexponential_mortality.pdf" .
for extension in aux log out; do
  if [[ -f "$build_dir/shorter_subexponential_mortality.$extension" ]]; then
    unlink "$build_dir/shorter_subexponential_mortality.$extension"
  fi
done
