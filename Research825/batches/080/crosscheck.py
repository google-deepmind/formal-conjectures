"""Independent CRT enumeration for the particular 452 pattern. Python 3."""
from itertools import product
from math import isqrt,prod

def prime(x):
    return x>=2 and all(x%p for p in range(2,isqrt(x)+1))
P=[n for n in range(2,10001) if prime(n)]
S={s*p for p in P for s in [-1,1]}
for p in P:
    if p>len(S):break
    freq=[0]*p
    for x in S:freq[x%p]+=1
    r=freq.index(min(freq))
    S={x for x in S if x%p!=r}
T=sorted(S)[59:2209]
H=[x-T[0] for x in T]
assert len(set(H))==2150 and max(H)==18876
assert sum(map(prime,range(18878)))==2149
assert all(any(not prime(a+h) for h in H) for a in range(1,len(H)+1))
rules=[]
for p in P:
    if p>len(H):break
    vals=sorted(set(range(p))-{-h%p for h in H})
    assert vals
    rules.append((len(vals),p,vals))
rules.sort()
split=121
assert [n for n,_,_ in rules[:split]]==[1]*106+[2]*6+[3]*6+[4]*3
B=prod(p for _,p,_ in rules[:split])
assert B>2*10**278
# Orthogonal CRT idempotents, without recursive lifting.
def term(p,r):
    z=B//p
    return z*pow(z,-1,p)*r%B
base=sum(term(p,rs[0]) for _,p,rs in rules[:106])%B
C=[[term(p,r) for r in rs] for _,p,rs in rules[106:split]]
tests=[(p,set(rs)) for _,p,rs in rules[split:]]
count=0
for terms in product(*C):
    x=(base+sum(terms))%B
    assert x>len(H)
    for p,R in tests:
        if x%p not in R:break
    else:raise AssertionError(x)
    count+=1
assert count==2985984
print("452 orthogonal CRT",count,B)
