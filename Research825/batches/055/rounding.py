"""ID 329. Exact marginal-preserving rounding on selected Fano grids."""
from itertools import product
from functools import lru_cache
from collections import Counter

def discrepancy(W,sets):
    return max([abs(sum(W[i] for i in row)) for row in sets]+[0])

def best(n,sets,mask):
    return min((discrepancy(w,sets),w) for w in product(*[(-1,1) if mask>>i&1 else (0,) for i in range(n)]))

n=7
S=[[(x+y)%7 for x in (0,1,3)] for y in range(7)]
assert all(sum(i in row for row in S)==3 for i in range(n))
opt=[best(n,S,m) for m in range(128)]
assert max(a for a,w in opt)==opt[-1][0]==3
print("329 restricted optima", sorted(Counter(a for a,w in opt).items()))
def roundall(x,D):
    if D==1:
        return [x]
    mask=sum((u%2)<<i for i,u in enumerate(x))
    w=opt[mask][1]
    out=[]
    for sign in (-1,1):
        y=tuple((u+sign*v)//2 for u,v in zip(x,w))
        assert all(0<=u<=D//2 for u in y)
        out.extend(roundall(y,D//2))
    return out

# Two levels on a line and its complement, then two levels on all supports.
def test(x,D):
    out=roundall(x,D)
    assert len(out)==D and list(map(sum,zip(*out)))==list(x)
    err=max(discrepancy([D*v-u for u,v in zip(x,y)],S) for y in out)
    assert err<=3*(D-1)
    return err
for D in (2,4,8,16,32):
    xs=[tuple(j if i in S[0] else k for i in range(7)) for j,k in product(range(D+1),repeat=2)]
    xs+=[tuple(j if m>>i&1 else 0 for i in range(n)) for m in range(128) for j in (1,D-1)]
    print("329 denominator, trials, max scaled error",D,len(xs),max(test(x,D) for x in xs))
assert best(0,[],0)[0]==best(2,[[],[]],3)[0]==0
