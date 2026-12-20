#!/bin/sh
set -eu
cd "$(dirname "$0")"
for i in 596 597 598 599 600; do python3 "$i.py"; done
