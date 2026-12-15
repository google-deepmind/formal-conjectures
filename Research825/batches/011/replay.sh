#!/bin/sh
set -eu
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1
for program in expansion theta linear perfect arbitrary
do
  python3 "$program.py"
done
