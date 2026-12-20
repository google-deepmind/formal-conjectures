#!/bin/sh
set -eu
cd "$(dirname "$0")"
for i in 536 537 538 539 540; do python3 "$i.py"; done
