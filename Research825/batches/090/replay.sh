#!/bin/sh
set -eu
cd "$(dirname "$0")"
for i in 501 502 503 504 505; do python3 "$i.py"; done
