#!/usr/bin/env bash
set -euo pipefail

rm -f paper/page_preview-*.png
cd paper
pdflatex -interaction=nonstopmode main.tex > /dev/null
pdflatex -interaction=nonstopmode main.tex
pdftoppm -png -r 150 main.pdf page_preview
cd ..
echo "LOG_HITS=$(grep -cE 'Overfull|Underfull|Warning:|Error:|Undefined' paper/main.log || true)"
grep -nE 'Overfull|Underfull|Warning:|Error:|Undefined' paper/main.log || true
tar -czf /tmp/birk41_out.tgz certificates figures audit_axioms.txt paper/main.pdf paper/main.log paper/page_preview-*.png
echo "PDF_DONE_REMOTE"
