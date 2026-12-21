#!/bin/sh
set -eu
cd "$(dirname "$0")"
for i in 641 642 643 644 645; do python3 "$i.py"; done
