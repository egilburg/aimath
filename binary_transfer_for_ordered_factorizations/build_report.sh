#!/bin/sh
set -eu
cd "$(dirname "$0")"
export SOURCE_DATE_EPOCH=1798156800 FORCE_SOURCE_DATE=1
scratch=$(mktemp -d)
trap 'for suffix in aux log out pdf; do path="$scratch/binary_transfer_for_ordered_factorizations.$suffix"; if [ -f "$path" ]; then unlink "$path"; fi; done; rmdir "$scratch"' EXIT
for pass in 1 2; do
  pdflatex -halt-on-error -interaction=nonstopmode -output-directory="$scratch" binary_transfer_for_ordered_factorizations.tex
done
mv "$scratch/binary_transfer_for_ordered_factorizations.pdf" .
