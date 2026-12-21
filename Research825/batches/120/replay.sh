#!/bin/sh
set -eu
cd "$(dirname "$0")"
for i in 651 652 653 654 655; do python3 "$i.py"; done
