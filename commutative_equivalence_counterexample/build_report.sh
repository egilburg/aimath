#!/bin/sh
set -eu
cd "$(dirname "$0")"
export TZ=UTC SOURCE_DATE_EPOCH=1797897600 FORCE_SOURCE_DATE=1
name=a_counterexample_to_the_commutative_equivalence_conjecture
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
for pass in 1 2; do
    pdflatex -halt-on-error -file-line-error -interaction=nonstopmode -no-shell-escape \
        -output-directory="$out" "$name.tex"
done
cp "$out/$name.pdf" "$name.pdf"
