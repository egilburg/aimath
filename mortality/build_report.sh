#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export SOURCE_DATE_EPOCH=1798156800 FORCE_SOURCE_DATE=1
stem=exponential_mortality_bound_for_finite_real_matrix_monoids
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT
cp "$stem.tex" preamble.tex disclosure.tex bibliography.bib "$scratch/"
(
  cd "$scratch"
  pdflatex -interaction=nonstopmode -halt-on-error "$stem.tex"
  bibtex "$stem"
  pdflatex -interaction=nonstopmode -halt-on-error "$stem.tex"
  pdflatex -interaction=nonstopmode -halt-on-error "$stem.tex"
)
cp "$scratch/$stem.pdf" "$stem.pdf"
