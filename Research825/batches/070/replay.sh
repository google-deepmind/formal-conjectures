#!/bin/sh
set -eu
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1
for program in thirty twentynine twentyeight census eds emirp
do
  python3 "$program.py"
done
