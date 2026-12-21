#!/bin/sh
set -eu
cd "$(dirname "$0")"
for i in 631 632 633 634 635; do python3 "$i.py"; done
