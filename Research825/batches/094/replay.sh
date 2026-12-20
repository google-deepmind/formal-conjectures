#!/bin/sh
set -eu
cd "$(dirname "$0")"
for i in 521 522 523 524 525; do python3 "$i.py"; done
