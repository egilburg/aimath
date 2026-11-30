#!/bin/sh
set -eu
cd "$(dirname "$0")"
export SOURCE_DATE_EPOCH=1795910400 FORCE_SOURCE_DATE=1
exec latexmk -pdf -interaction=nonstopmode -halt-on-error bounded_rational_code_factors.tex
