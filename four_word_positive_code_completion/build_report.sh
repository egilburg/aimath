#!/bin/sh
set -eu
cd "$(dirname "$0")"
export SOURCE_DATE_EPOCH=1798156800 FORCE_SOURCE_DATE=1
scratch=$(mktemp -d)
trap 'for suffix in aux log out pdf; do path="$scratch/four_word_positive_code_completion.$suffix"; if [ -f "$path" ]; then unlink "$path"; fi; done; rmdir "$scratch"' EXIT
for pass in 1 2; do
  pdflatex -halt-on-error -interaction=nonstopmode -output-directory="$scratch" four_word_positive_code_completion.tex
done
mv "$scratch/four_word_positive_code_completion.pdf" .
