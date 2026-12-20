#!/bin/sh
set -eu
cd "$(dirname "$0")"
for i in 526 527 528 529 530; do python3 "$i.py"; done
