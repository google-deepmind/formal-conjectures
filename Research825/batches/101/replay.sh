#!/bin/sh
set -eu
cd "$(dirname "$0")"
for i in 556 557 558 559 560; do python3 "$i.py"; done
