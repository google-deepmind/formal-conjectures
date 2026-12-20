#!/bin/sh
set -eu
cd "$(dirname "$0")"
for i in 551 552 553 554 555; do python3 "$i.py"; done
