#!/bin/sh
set -eu
cd "$(dirname "$0")"
for n in 450 451 452 453 454
do
  python3 "$n.py"
done
