#!/bin/sh
set -eu
cd "$(dirname "$0")"
for i in 571 572 573 574 575; do python3 "$i.py"; done
