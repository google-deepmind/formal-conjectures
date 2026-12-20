#!/bin/sh
set -eu
cd "$(dirname "$0")"
for i in 511 512 513 514 515; do python3 "$i.py"; done
