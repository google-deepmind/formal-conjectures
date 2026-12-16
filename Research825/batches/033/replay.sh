#!/bin/sh
set -eu
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1
for program in frequency wellin wedge bounded uniform
do
  python3 "$program.py"
done
