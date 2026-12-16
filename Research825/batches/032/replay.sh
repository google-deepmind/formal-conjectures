#!/bin/sh
set -eu
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1
for program in passage bmo5 bmo8 cycles cuts rule
do
  python3 "$program.py"
done
