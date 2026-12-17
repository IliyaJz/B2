#!/bin/sh
set -eu
cd "$(dirname "$0")"
for pass in 1 2 3; do
    pdflatex -halt-on-error -interaction=nonstopmode -file-line-error B2.tex >build.stdout || { tail -40 build.stdout; exit 1; }
done
if grep -E 'Warning|Overfull|Underfull|^!|undefined references' B2.log; then exit 1; fi
grep 'Output written' B2.log
