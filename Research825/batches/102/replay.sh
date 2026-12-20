#!/bin/sh
set -eu
cd "$(dirname "$0")"
for i in 561 562 563 564 565; do python3 "$i.py"; done
