#!/bin/sh
set -eu
cd "$(dirname "$0")"
export SOURCE_DATE_EPOCH=1796256000 FORCE_SOURCE_DATE=1
exec latexmk -pdf -interaction=nonstopmode -halt-on-error real_corank_one_projection_monoids.tex
