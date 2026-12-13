#!/bin/sh
set -eu
cd "$(dirname "$0")"
export SOURCE_DATE_EPOCH=1797120000
export FORCE_SOURCE_DATE=1
report_build=$(mktemp -d)
trap 'rm -rf "$report_build"' EXIT
latexmk -pdf -halt-on-error -interaction=nonstopmode -outdir="$report_build" four_word_positive_code_completion.tex
cp "$report_build/four_word_positive_code_completion.pdf" four_word_positive_code_completion.pdf
