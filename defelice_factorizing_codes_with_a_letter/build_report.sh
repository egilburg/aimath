#!/usr/bin/env sh
set -eu
cd "$(dirname "$0")"
exec latexmk -pdf -halt-on-error -interaction=nonstopmode -file-line-error defelice_factorizing_codes_with_a_letter.tex
