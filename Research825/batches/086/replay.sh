#!/bin/sh
set -eu
cd "$(dirname "$0")"
for i in 481 482 483 484 485; do python3 "$i.py"; done
