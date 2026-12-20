#!/bin/sh
set -eu
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
for p in square bricks two; do python3 "$p.py"; done
