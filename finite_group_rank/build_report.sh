#!/bin/sh
# Copy beside the main TeX file. Use the same epoch for every build of an edition.
set -eu
cd "$(dirname "$0")"
usage() {
    echo "usage: sh build_report.sh EPOCH SOURCE.tex (package basename)" >&2
    exit 2
}
[ "$#" -eq 2 ] || usage
case "$1" in ''|*[!0-9]*) usage ;; esac
case "$2" in -*|*/*) usage ;; *.tex) ;; *) usage ;; esac
export TZ=UTC SOURCE_DATE_EPOCH="$1" FORCE_SOURCE_DATE=1
mkdir -p build
python3 -B figure.py
latexmk -norc -g -pdf -no-shell-escape -interaction=nonstopmode -halt-on-error \
    -outdir=build "$2"
