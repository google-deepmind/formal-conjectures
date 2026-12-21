#!/bin/sh
set -eu
cd "$(dirname "$0")"
for i in 646 647 648 649 650; do python3 "$i.py"; done
