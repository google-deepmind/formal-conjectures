#!/bin/sh
set -eu
cd "$(dirname "$0")"
for i in 461 462 463 464; do python3 "$i.py"; done
