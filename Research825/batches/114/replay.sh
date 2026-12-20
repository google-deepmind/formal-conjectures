#!/bin/sh
set -eu
cd "$(dirname "$0")"
for i in 621 622 623 624 625; do python3 "$i.py"; done
