#!/bin/sh
set -eu

cd "$(dirname "$0")"
set -- ./undecidability_of_abstract_freeness_on_two_letters.tex ./deciding_abstract_freeness_in_free_associative_algebras.tex
for source do
    if [ -f "$source" ]; then
        build_dir=$(mktemp -d)
        trap 'rm -rf "$build_dir"' EXIT HUP INT TERM
        stem=$(basename "$source" .tex)
        if ! latexmk -quiet -xelatex -halt-on-error -interaction=nonstopmode -outdir="$build_dir" "$source"; then
            if [ -f "$build_dir/$stem.log" ]; then tail -50 "$build_dir/$stem.log" >&2; fi
            exit 1
        fi
        cp "$build_dir/$stem.pdf" "$stem.pdf"
        if [ "${REPORT_SAVE_LOG:-0}" = 1 ]; then cp "$build_dir/$stem.log" "$stem.log"; fi
        exit 0
    fi
done
printf '%s\n' 'Report source file not found.' >&2
exit 1
