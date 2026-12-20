#!/bin/sh
set -eu
cd "$(dirname "$0")"
for i in 606 607 608 609 610; do python3 "$i.py"; done
