#!/bin/sh
set -eu
cd "$(dirname "$0")"
for i in 656 657 658 659 660; do python3 "$i.py"; done
