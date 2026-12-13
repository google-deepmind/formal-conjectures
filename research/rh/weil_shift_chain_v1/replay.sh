#!/usr/bin/env bash
# Use the source-bound AEGIS L138 cache. Exclude unlisted objects and old outputs.
set -euo pipefail
cache=$(realpath "${1:?pass the extended/cache directory of the L138 replay kit}")
project=$(realpath "${2:?pass the prepared Lake checkout}")
src=$(cd "$(dirname "$0")" && pwd)
unset LEAN_PATH
export LEAN_NUM_THREADS=1
test "$(cat "$project/lean-toolchain")" = leanprover/lean4:v4.33.1
printf 'c8ffc0d59f492007162fe54c68396e4b9f2f305fcf69210a7fbaf0b18fcd8cd9  %s\n' \
  "$project/lake-manifest.json" | sha256sum -c -
test "$(git -C "$project/.lake/packages/mathlib" rev-parse HEAD)" = 0df444a360eaa60ab8c11dca51a86af692955474
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
cd "$work"
python3 -I - "$cache" <<'PY'
from hashlib import sha256
from pathlib import Path
import sys
cache = Path(sys.argv[1])
table = (cache / 'cache.tsv').read_bytes()
if sha256(table).hexdigest() != '3a26c3117d983a591604b6d5f95de913342b587d0e651f8b66168f481858994b':
    sys.exit("Wrong cache manifest")
for line in table.decode().splitlines():
    mod, src, obj = line.split('\t')
    for sub, ext, digest in [('source', '.lean', src), ('oleans', '.olean', obj)]:
        path = Path(mod.replace('.', '/') + ext)
        data = (cache / sub / path).read_bytes()
        if sha256(data).hexdigest() != digest:
            sys.exit(f"Wrong digest for {path}")
        if ext == '.olean':
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(data)
print("Verified 176 source and object pairs")
PY
bin="$(cd "$project" && lake env lean --print-prefix)/bin"
libs="$(cd "$project" && lake env printenv LEAN_PATH)"
export LEAN_PATH="$work:$libs"
modules=(WeilMirrorCrossV1 WeilMirrorWindowV1 WeilShiftChainV1 WeilShiftSineV1
         WeilShiftPrimeV1 WeilDyadicChainV1 WeilDyadicPrimeV1 WeilUnequalChainV1 WeilJointPrimeV1)
for m in "${modules[@]}";do
  cp "$src/$m.lean" .
  "$bin/lean" --trust=0 -DwarningAsError=true -j1 --tstack=65536 \
    -o "$m.olean" "$m.lean" | tee "$m.log"
  python3 -I - "$m" <<'PY'
from pathlib import Path
import re, sys
name = sys.argv[1]
want = re.findall(r"^#print axioms (\S+)", Path(name+'.lean').read_text(), re.M)
got = re.findall(r"'([^']+)' depends on axioms: \[([^\]]+)\]", Path(name+'.log').read_text())
if not want or [n for n,a in got] != want or any(
    set(a.split(', ')) - {'propext', 'Classical.choice', 'Quot.sound'} for n,a in got
):
    sys.exit(f"Unexpected axiom report in {name}")
PY
done
for m in "${modules[@]}";do
  "$bin/leanchecker" -v "$m"
done
