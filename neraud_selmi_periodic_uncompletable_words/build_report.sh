#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export SOURCE_DATE_EPOCH=1798156800 FORCE_SOURCE_DATE=1
stem=neraud_selmi_periodic_uncompletable_words
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT
cp "$stem.tex" disclosure.tex "$scratch/"
mkdir -p "$scratch/verification"
cp verification/check_lift.py "$scratch/verification/"
(
  cd "$scratch"
  pdflatex -interaction=nonstopmode -halt-on-error "$stem.tex"
  pdflatex -interaction=nonstopmode -halt-on-error "$stem.tex"
)
cp "$scratch/$stem.pdf" "$stem.pdf"
