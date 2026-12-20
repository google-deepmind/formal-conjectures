"""ID 416, Python 3.10+ standard library. Exact search, allowing repeated bases."""
from math import gcd
from collections import defaultdict

def val(x,p):
    assert x>0
    j=0
    while x%p==0:
        j+=1
        x//=p
    return j

def check(z,terms):
    assert sum(x**6 for x in terms)==z**6
    for p in (2,3,7):
        x,=[a for a in terms if a%p]
        exps=[val(a,p) for a in terms if a%p==0]
        t=min(exps)
        v=6*t+val(exps.count(t),p)
        assert val(z**6-x**6,p)==v
        if p!=7:
            assert max(val(z-x,p),val(z+x,p))==v-1
        print(p, x, t, exps.count(t), v)

# 2026 near miss credited to John Pearson. Six summands satisfy n >= k.
check(32673727,[31884216,21743400,17333484,16860816,14329791,10874440])

B=3500
M=7**6
d=[x**6 for x in range((B-1)//7+1)]
pairs={x+y for i,x in enumerate(d) for y in d[:i+1]}
prior=defaultdict(list)
tried=0
for z in range(1,B+1):
    if z%7==0:
        continue
    r=pow(z,6,M)
    if gcd(z,6)==1:
        for x in prior[r]:
            q=(z**6-x**6)//M
            tried+=1
            if any(q-s in pairs for s in pairs if s<=q//2):
                raise AssertionError((z,x))
    prior[r].append(z)
print('bound, residue-compatible pairs, distinct two-sums:',B,tried,len(pairs))
