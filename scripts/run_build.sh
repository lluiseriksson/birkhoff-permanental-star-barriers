#!/usr/bin/env bash
set -euo pipefail

/srv/venv/science/bin/python -u python/verify_birkhoff_stars.py
lake build
lake env lean lean/AuditAxioms.lean > audit_axioms.txt 2>&1
cat audit_axioms.txt
echo "CLASSICAL_HITS=$(grep -c 'Classical.choice' audit_axioms.txt || true)"
echo "SORRY_HITS=$(grep -c 'sorryAx' audit_axioms.txt || true)"
echo "UNKNOWN_HITS=$(grep -c 'unknownIdentifier' audit_axioms.txt || true)"

/srv/venv/science/bin/pytest -q tests/test_adversarial.py
/srv/venv/science/bin/python -u python/generate_figures.py

(cd paper && pdflatex -interaction=nonstopmode main.tex > /dev/null && pdflatex -interaction=nonstopmode main.tex && pdftoppm -png -r 150 main.pdf page_preview)
echo "LOG_HITS=$(grep -cE 'Overfull|Underfull|Warning:|Error:|Undefined' paper/main.log || true)"
grep -nE 'Overfull|Underfull|Warning:|Error:|Undefined' paper/main.log || true

tar -czf /tmp/birk41_out.tgz certificates figures audit_axioms.txt paper/main.pdf paper/main.log paper/page_preview-*.png
echo "ALL_DONE_REMOTE"
