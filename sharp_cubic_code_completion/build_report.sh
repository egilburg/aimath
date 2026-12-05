#!/bin/sh
set -eu
cd "$(dirname "$0")"
export SOURCE_DATE_EPOCH=1796428800 FORCE_SOURCE_DATE=1 TZ=UTC
exec latexmk -norc -pdf -interaction=nonstopmode -halt-on-error sharp_cubic_code_completion.tex
