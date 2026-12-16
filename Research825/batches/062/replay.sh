#!/bin/sh
set -eu
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1
for program in modes rotate abundant powers dual
do
  python3 "$program.py"
done
