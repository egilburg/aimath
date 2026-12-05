#!/bin/sh
set -eu
cd "$(dirname "$0")"
export SOURCE_DATE_EPOCH=1796371200 FORCE_SOURCE_DATE=1 TZ=UTC
exec latexmk -norc -pdf -interaction=nonstopmode -halt-on-error bounded_rational_code_factors.tex
