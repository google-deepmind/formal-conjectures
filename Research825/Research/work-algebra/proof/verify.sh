#!/bin/sh
set -eu
cd "$(dirname "$0")"
export LEAN_PATH="$PWD"
lean --version
for file in Table Basics Chain Blocks Witness; do
  echo "Checking $file.lean"
  lean -j4 -o "$file.olean" "$file.lean"
done
