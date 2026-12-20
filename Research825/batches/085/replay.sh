#!/bin/sh
set -eu
cd "$(dirname "$0")"
for i in 476 477 478 479 480; do python3 "$i.py"; done
