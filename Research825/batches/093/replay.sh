#!/bin/sh
set -eu
cd "$(dirname "$0")"
for i in 516 517 518 519 520; do python3 "$i.py"; done
