#!/bin/sh
set -eu
cd "$(dirname "$0")"
for i in 546 547 548 549 550; do python3 "$i.py"; done
