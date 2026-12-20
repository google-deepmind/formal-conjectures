#!/bin/sh
set -eu
cd "$(dirname "$0")"
for i in 616 617 618 619 620; do python3 "$i.py"; done
