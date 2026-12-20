#!/bin/sh
set -eu
cd "$(dirname "$0")"
for i in 581 582 583 584 585; do python3 "$i.py"; done
