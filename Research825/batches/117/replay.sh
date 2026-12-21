#!/bin/sh
set -eu
cd "$(dirname "$0")"
for i in 636 637 638 639 640; do python3 "$i.py"; done
