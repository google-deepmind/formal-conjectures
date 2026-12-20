#!/bin/sh
set -eu
cd "$(dirname "$0")"
for i in 506 507 508 509 510; do python3 "$i.py"; done
