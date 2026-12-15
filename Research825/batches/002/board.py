"""Row 012. Check Kitamura's archived board independently with Python integers.
Default: full red side and all legal starts for selected blue differences.
Optional positional arguments specify individual positive differences.
"""
import base64
import hashlib
import math
from pathlib import Path
import struct
import sys

DIGEST = "a99216489ea332cc0b312fa5aa04a88e67b6db919922d161e3059106bc76351c"
R, P, W = 177147, 354301, 88985
N = 2*R*R - 1
MAX_D = (N-1)//(R-1)
FULL = (1 << W)-1


def decode():
    raw = base64.b64decode(Path(__file__).with_name("colouring.g14.b64").read_bytes())
    assert len(raw) == 69180 and hashlib.sha256(raw).hexdigest() == DIGEST
    assert raw[:8] == b'G14COL01'
    r,p,w,n,c,b = struct.unpack_from(">6I", raw, 8)
    assert (r,p,w,n,c,b) == (R,P,W,1400,2577,4078)
    mask = struct.unpack_from(f">{n}I", raw, 32)
    pos = 32 + 4*n
    records = list(struct.iter_unpack(">3I", raw[pos:pos+12*c]))
    cols = {k:(f,h) for k,f,h in records}
    assert len(cols)==c and all(0<=k<P for k in cols)
    extra = {k:set() for k,(f,_) in cols.items() if not f}
    for x, in struct.iter_unpack(">Q", raw[pos+12*c:]):
        assert 1 <= x <= N
        extra[x%P].add(x//P)
    assert sum(map(len,extra.values())) == b
    return mask,cols,extra


def modular_cap(S,m):
    S = set(S)
    assert all(0<=x<m for x in S)
    for y in S:
        assert all((2*y-x)%m not in S for x in S if x!=y)


def check_red_and_build():
    mask,cols,extra = decode()
    assert N < 2*P*W
    modular_cap(cols,P)
    modular_cap(mask,W)
    for rows in extra.values():
        for y in rows:
            assert all(2*y-x not in rows for x in rows if x<y)
    base = {}
    count = sum(map(len, extra.values()))
    for c,(f,h) in cols.items():
        if not f:
            continue
        assert math.gcd(f,W)==1
        rows = [(f*k+h)%W for k in mask]
        assert len(set(rows))==len(rows)
        count += sum(1<=c+P*y<=N for x in rows for y in (x,x+W))
        bits = sum(1 << x for x in rows)
        base[c] = bits | (bits << W)
    print("Red side verified. Columns, repair columns, red positions",len(cols),len(extra),count)
    return base,extra


def check_step(d,base,extra):
    assert 1 <= d <= MAX_D
    inv = pow(d,-1,P)
    last = N-(R-1)*d
    # a = k*d + y*P, 0 <= k < P. Each column has a unique phase modulo P.
    events = []
    for c,bits in base.items():
        t = (c*inv)%P
        events.append((t,bits))
        if t < R-1:
            events.append((t+P,bits))
    patches = []
    for c,rows in extra.items():
        t = (c*inv)%P
        patches.extend([(t,rows),(t+P,rows)])
    fallback = 0
    for j in range(16):
        lo,hi = P*j//16, P*(j+1)//16  # [lo, hi)
        # Shared phases belong to every length-R window in this bin.
        covered = 0
        for t,bits in events:
            if hi-1 <= t < lo+R:
                covered |= bits >> ((t*d//P)%W)
        missing = FULL & ~covered
        while missing:
            bit = missing & -missing
            missing ^= bit
            residue = bit.bit_length()-1
            for y in range(residue-4*W, last//P+1, W):
                assert -4*W <= -d
                left = max(lo, (1-y*P+d-1)//d)
                right = min(hi, (last-y*P)//d+1)
                if left >= right:
                    continue
                fallback += 1
                hits = []
                for t,bits in events:
                    if left<=t<right+R-1 and (bits >> ((y+t*d//P)%W))&1:
                        hits.append(t)
                for t,rows in patches:
                    if left<=t<right+R-1 and (y+t*d//P) in rows:
                        hits.append(t)
                # A red hit at t covers every start k in [t-R+1,t].
                frontier = left
                for t in sorted(hits):
                    if t-R+1>frontier or frontier>=right:
                        break
                    frontier = max(frontier,t+1)
                assert frontier>=right, ("blue progression",d,frontier*d+y*P)
    return last,fallback


if __name__ == "__main__":
    assert __debug__
    base,extra = check_red_and_build()
    steps = sorted(set(map(int,sys.argv[1:]))) if sys.argv[1:] else [
        1,2,3,7,11,101,8192,W-1,W,W+1,R-1,R,R+1,2*W,MAX_D-1,MAX_D]
    results = [check_step(d,base,extra) for d in steps]
    print("Blue differences checked",steps)
    print("Legal starts and fallback bins with fixed y",*map(sum,zip(*results)))
