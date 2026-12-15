"""Optional check against the pinned FixedBoard.lean without running any external code."""
from ast import literal_eval
import re
from hashlib import sha256
from pathlib import Path
import sys
from board import decode, R, P, W

DIGEST = "954d18262145520271f621f8a5101c158fa7873878147ec43d48571115e6382b"


def compare(path):
    raw = Path(path).read_bytes()
    assert sha256(raw).hexdigest() == DIGEST
    src = raw.decode()
    defs = dict(re.findall(r"^def (\w+) : List [^\n]*? := (.*)$", src, re.M))

    def read(name):
        s = defs[name]
        if s.startswith('List.flatten '):
            names = s.removeprefix('List.flatten ')[1:-1].split(', ')
            return [x for child in names for x in read(child)]
        return literal_eval(s)

    mask, cols, extra = decode()
    for c,n in [('P', P), ('R', R), ('W', W)]:
        assert f'abbrev {c} : Nat := {n}\n' in src
    assert list(mask) == read("baseMask")
    assert list(cols) == read("columnKeys")
    assert [(k,f,h) for k,(f,h) in cols.items()] == read("records")
    rows = {int(c):set(read(name)) for c,name in
            re.findall(r"^  \| (\d+) => (rows_\d+)$",src,re.M)}
    assert rows == extra
    print("Match for mask, columns, coefficients, repair rows and parameters.")


if __name__ == "__main__":
    assert __debug__
    compare(sys.argv[1])
