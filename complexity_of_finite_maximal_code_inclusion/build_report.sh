#!/bin/sh
set -eu
cd "$(dirname "$0")"
export SOURCE_DATE_EPOCH=1796371200 FORCE_SOURCE_DATE=1 TZ=UTC
exec latexmk -norc -pdf -interaction=nonstopmode -halt-on-error complexity_of_finite_maximal_code_inclusion.tex
