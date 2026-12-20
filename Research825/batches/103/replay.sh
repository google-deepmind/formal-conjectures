#!/bin/sh
set -eu
cd "$(dirname "$0")"
for i in 566 567 568 569 570; do python3 "$i.py"; done
