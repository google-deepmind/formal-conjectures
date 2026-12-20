#!/bin/sh
# Run from the root of the external checkout with the pinned Lean and mathlib.
set -eu
d=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
test "$(git rev-parse HEAD)" = "952f7f06e4f2cf7b19f1e1f8e8947ba80430d05e"
sha256sum -c "$d/external.sha256"
lake build Solution
lake env lean "$d/Replay.lean"
