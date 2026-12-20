#!/bin/sh
set -eu
cd "$(dirname "$0")"
for i in 491 492 493 494 495; do python3 "$i.py"; done
