#!/bin/sh
set -eu
cd "$(dirname "$0")"
for i in 601 602 603 604 605; do python3 "$i.py"; done
