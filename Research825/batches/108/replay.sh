#!/bin/sh
set -eu
cd "$(dirname "$0")"
for i in 591 592 593 594 595; do python3 "$i.py"; done
