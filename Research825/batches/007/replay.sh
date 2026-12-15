#!/bin/sh
set -eu
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1
tempdir=$(mktemp -d)
trap 'rm -rf "$tempdir"' EXIT
python3 sums.py
python3 products.py
python3 sidon.py
c++ -std=c++17 -O3 -Wall -Wextra -pedantic fibres.cpp -o "$tempdir/fibres"
"$tempdir/fibres" 27 > "$tempdir/direct"
c++ -std=c++17 -O3 -Wall -Wextra -pedantic search.cpp -o "$tempdir/search"
limit=${DICE_LIMIT:-27}
"$tempdir/search" "$limit" > "$tempdir/dfs"
python3 eliminate.py "$tempdir/direct" "$tempdir/dfs" "$limit"
