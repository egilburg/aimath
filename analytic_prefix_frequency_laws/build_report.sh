#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export SOURCE_DATE_EPOCH=1798243200 FORCE_SOURCE_DATE=1
stem=analytic_laws_for_recognizable_prefix_frequencies
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT
cp "$stem.tex" disclosure.tex bibliography.bib bibliography_foundations.bib "$scratch/"
(
  cd "$scratch"
  pdflatex -interaction=nonstopmode -halt-on-error "$stem.tex"
  bibtex "$stem"
  pdflatex -interaction=nonstopmode -halt-on-error "$stem.tex"
  pdflatex -interaction=nonstopmode -halt-on-error "$stem.tex"
)
cp "$scratch/$stem.pdf" "$stem.pdf"
