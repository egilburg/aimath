#!/bin/sh
set -eu
cd "$(dirname "$0")"
export SOURCE_DATE_EPOCH=1796083200 FORCE_SOURCE_DATE=1
exec latexmk -pdf -interaction=nonstopmode -halt-on-error binary_transfer_for_ordered_factorizations.tex
