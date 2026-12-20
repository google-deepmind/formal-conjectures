#!/bin/sh
set -eu
cd "$(dirname "$0")"
for i in 541 542 543 544 545; do python3 "$i.py"; done
