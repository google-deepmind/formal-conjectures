#!/bin/sh
set -eu
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1
for program in dubner egh energy exponent fusible band
do
  python3 "$program.py"
done
