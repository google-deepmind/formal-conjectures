"""Independent check of row order, entries and equations of the Lean table."""
from pathlib import Path
from hashlib import sha256
import re
source = Path(__file__).with_name("Table.lean").read_text()
tokens = iter(re.findall(r"Nat\.ble y (\d+)|(0x[0-9a-f]+)",source))
def tree(lo, hi):
    split, value = next(tokens)
    if value:
        assert lo == hi
        return [int(value,16)]
    m = int(split)
    assert lo <= m < hi
    return tree(lo,m)+tree(m+1,hi)
N = 377
rows = tree(0,N-1)
assert len(rows) == N and next(tokens,None) is None
op = [[(n >> (9*x)) & 511 for x in range(N)] for n in rows]
assert all(sorted(row) == list(range(N)) for row in op)
digest = sha256("".join(" ".join(map(str,row))+"\n" for row in op).encode()).hexdigest()
assert digest == "b19ebe34159e7744809ed4812fae52d0c69adffff3d00c03bfadd7839092e148"
for x in range(N):
    for y in range(N):
        a = op[y][x]
        b = op[a][y]
        c = op[x][b]
        assert op[y][c] == x
fails = [x for x in range(N) if op[op[op[x][x]][x]][x] != x]
assert fails == list(range(275))
print(f"E677 checks: {N*N}. E255 failures: {len(fails)}. SHA-256: {digest}")
