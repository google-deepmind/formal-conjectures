#!/bin/sh
set -eu
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1
for program in coprime infinite mixed moves gaps
do
  python3 "$program.py"
done
