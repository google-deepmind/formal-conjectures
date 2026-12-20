#!/bin/sh
set -eu
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
for p in moser distance harmonic euclid; do python3 "$p.py"; done
