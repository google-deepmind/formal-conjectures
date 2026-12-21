#!/bin/sh
set -eu
cd "$(dirname "$0")"
for i in 626 627 628 629 630; do python3 "$i.py"; done
