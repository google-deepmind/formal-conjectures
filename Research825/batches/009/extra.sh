#!/bin/sh
set -eu
cd "$(dirname "$0")/../.."
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
lake build APMinimum DoubleProduct
lake env lean --stdin <batches/009/Evaluate.lean.example > "$work/eval"
cmp checks/eval009.log "$work/eval"
c++ -std=c++17 -O3 -Wall -Wextra -pedantic -D_GLIBCXX_ASSERTIONS batches/009/period.cpp -o "$work/period"
"$work/period" > "$work/table"
cmp checks/period009.log "$work/table"
python3 -B - <<'PY'
from ast import literal_eval
assert __debug__
a=[literal_eval(l.split("offsets ")[1].split(" ",3)[3]) for l in open("checks/finite009.log") if "increment, offsets" in l]
b=[list(map(int,l.split()[1:])) for l in open("checks/period009.log") if l.startswith("offsets")]
assert len(a)==6 and a==b
print("Lean examples and C++ recurrence checks reproduced. All six offset arrays agree.")
PY
