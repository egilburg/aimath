#!/bin/sh
set -eu
cd "$(dirname "$0")"
export SOURCE_DATE_EPOCH=1795910400 FORCE_SOURCE_DATE=1
exec latexmk -pdf -interaction=nonstopmode -halt-on-error completing_codes_in_periodic_shifts.tex
