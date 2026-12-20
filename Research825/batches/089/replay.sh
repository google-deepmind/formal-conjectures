#!/bin/sh
set -eu
cd "$(dirname "$0")"
for i in 496 497 498 499 500; do python3 "$i.py"; done
