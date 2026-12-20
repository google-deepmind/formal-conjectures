#!/bin/sh
set -eu
cd "$(dirname "$0")"
for i in 576 577 578 579 580; do python3 "$i.py"; done
