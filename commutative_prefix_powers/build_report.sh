#!/bin/sh
set -eu
cd "$(dirname "$0")"
stem=commutatively_prefix_powers_of_finite_codes
export TZ=UTC SOURCE_DATE_EPOCH=1798200000 FORCE_SOURCE_DATE=1
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
for pass in 1 2; do
  pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode \
    -output-directory="$work" "$stem.tex" > "$work/output" || {
      cat "$work/output"
      exit 1
    }
done
if grep -E 'Overfull|undefined references|Rerun to get' "$work/$stem.log"; then
  exit 1
fi
cp "$work/$stem.pdf" "$stem.pdf"
