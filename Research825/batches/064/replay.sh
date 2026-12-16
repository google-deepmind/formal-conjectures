#!/bin/sh
set -eu
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1
for program in bigo extreme strict granville dedekind
do
  python3 "$program.py"
done
