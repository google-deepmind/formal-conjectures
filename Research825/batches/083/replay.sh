#!/bin/sh
set -eu
cd "$(dirname "$0")"
for i in 465 466 467 468 469; do python3 "$i.py"; done
