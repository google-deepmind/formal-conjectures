#!/bin/sh
set -eu
cd "$(dirname "$0")"
for i in 470 471 472 473 474; do python3 "$i.py"; done
