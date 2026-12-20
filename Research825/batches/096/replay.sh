#!/bin/sh
set -eu
cd "$(dirname "$0")"
for i in 531 532 533 534 535; do python3 "$i.py"; done
