#!/bin/sh
set -eu
cd "$(dirname "$0")"
for i in 611 612 613 614 615; do python3 "$i.py"; done
