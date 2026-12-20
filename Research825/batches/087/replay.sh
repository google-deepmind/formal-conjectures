#!/bin/sh
set -eu
cd "$(dirname "$0")"
for i in 486 487 488 489 490; do python3 "$i.py"; done
