#!/bin/sh
set -eu
cd "$(dirname "$0")"
export SOURCE_DATE_EPOCH=1797811200 FORCE_SOURCE_DATE=1
scratch=$(mktemp -d)
trap 'for suffix in aux log out pdf; do path="$scratch/exact_half_rank_mortality.$suffix"; if [ -f "$path" ]; then unlink "$path"; fi; done; rmdir "$scratch"' EXIT
for pass in 1 2; do
  pdflatex -halt-on-error -interaction=nonstopmode -output-directory="$scratch" exact_half_rank_mortality.tex
done
mv "$scratch/exact_half_rank_mortality.pdf" .
