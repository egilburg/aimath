#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export SOURCE_DATE_EPOCH=1798156800 FORCE_SOURCE_DATE=1
stem=deciding_abstract_freeness_in_free_associative_algebras
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT
cp "$stem.tex" disclosure.tex "$scratch/"
(
  cd "$scratch"
  pdflatex -interaction=nonstopmode -halt-on-error "$stem.tex"
  pdflatex -interaction=nonstopmode -halt-on-error "$stem.tex"
)
cp "$scratch/$stem.pdf" "$stem.pdf"
