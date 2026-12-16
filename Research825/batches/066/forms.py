"""ID 381. Exact checks for a mixed linear family and every allowed CRT class."""
from itertools import combinations
from math import gcd, isqrt, prod

F = [(1,0),(2,1),(3,2),(5,-6)]
P = [2,3,5,7,11,13,17]
W = prod(P)
assert all(a>0 and gcd(a,b)==1 for a,b in F)
for (a,b),(c,d) in combinations(F,2):
    delta = abs(a*d-b*c)
    assert gcd(W**2,delta)==delta and delta>0

def vals(n):
    return [a*n+b for a,b in F]

bad = {q:{n for n in range(q) if 0 in [v%q for v in vals(n)]} for q in P}
assert all(len(bad[q])<q for q in P)
allowed = [n for n in range(W) if gcd(prod(vals(n)),W)==1]
assert len(allowed)==prod(q-len(bad[q]) for q in P)
print('forbidden roots', {q: sorted(bad[q]) for q in P})
print('W, allowed',W,len(allowed))
for q in range(19,80):
    if any(q%d==0 for d in range(2,isqrt(q)+1)):
        continue
    for i in range(len(F)):
        inactive = [n for n in range(q*q) if vals(n)[i]%q != 0]
        fail = [n for n in inactive if prod(vals(n))%(q*q)==0]
        assert len(fail)==len(F)-1 and len(inactive)==q*(q-1)

N=10*W
prime=bytearray([1])*(N+1)
prime[:2]=bytes(2)
squarefree=bytearray([1])*(N+1)
for p in range(2,isqrt(N)+1):
    if prime[p]:
        prime[p*p::p]=bytes((N-p*p)//p+1)
        squarefree[p*p::p*p]=bytes(N//(p*p))
for j in range(len(F)):
    first = False
    anchor=sf=all_prime=0
    for u in allowed:
        n = W+u
        vs = vals(n)
        assert all(gcd(v,w)==1 for v,w in combinations(vs,2))
        if not prime[vs[j]]:
            continue
        anchor += 1
        if not all(squarefree[v] for v in vs):
            continue
        sf += 1
        if all(prime[v] for v in vs):
            all_prime += 1
        if not first and sum(prime[v] for v in vs)==1:
            print('only prime at',j,'n',n,'values',vs)
            first=True
    print('anchor, with squarefree product, all prime',anchor,sf,all_prime)
