#!/bin/sh
set -eu
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
for p in three powers exponents factorial; do python3 "$p.py"; done
