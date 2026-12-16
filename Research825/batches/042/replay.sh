#!/bin/sh
set -eu
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1
for program in thirteen fifteen kotzig composite gaps
do
  python3 "$program.py"
done
