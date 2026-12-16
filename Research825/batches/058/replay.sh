#!/bin/sh
set -eu
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1
for program in brauer brennan brocard eventual buchi
do
  python3 "$program.py"
done
