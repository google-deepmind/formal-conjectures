#!/bin/sh
set -eu
cd "$(dirname "$0")"
for i in 586 587 588 589 590; do python3 "$i.py"; done
