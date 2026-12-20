#!/bin/sh
set -eu
cd "$(dirname "$0")"
for n in 455 456 457 458 459; do python3 "$n.py"; done
