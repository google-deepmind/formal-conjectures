"""Permutation Euler polynomials before and after taking inertia invariants."""
from itertools import product
from collections import Counter

def polynomial(orbits):
    c=[1]
    for d in orbits:
        a=c+[0]*d
        for j,b in enumerate(c):
            a[j+d]-=b
        c=a
    return c

def check(p):
    G=frozenset(product(range(p),repeat=2))
    zero=frozenset({(0,0)})
    def add(a,b):
        return ((a[0]+b[0])%p,(a[1]+b[1])%p)
    lines={frozenset(((i*x)%p,(i*y)%p) for i in range(p)) for x,y in G-{(0,0)}}
    assert len(lines)==p+1
    for inertia in [zero,*lines,G]:
        # On inertia-invariant vectors, one basis element per orbit on G/H.
        def induced(H):
            V=frozenset(add(a,b) for a in H for b in inertia)
            return {g: min(add(g,b) for b in V) for g in G}
        tables=[induced(H) for H in lines]
        reg=induced(zero)
        def cycles(t,g):
            left=set(t.values())
            while left:
                a=min(left)
                j=0
                while a in left:
                    j+=1
                    left.remove(a)
                    a=t[add(a,g)]
                yield j
        for g in G:
            lhs=[d for t in tables for d in cycles(t,g)]
            rhs=[1]*p+list(cycles(reg,g))
            assert Counter(lhs)==Counter(rhs)
            assert polynomial(lhs)==polynomial(rhs)
    print("453 p, inertia-Frobenius tests",p,(p+3)*p*p)

for p in [2,3,5,7,11]:
    check(p)
# In a toy local divisor equation, extracting a p-th root can fail.
# A common pair of powers with 3*a=2*b recovers the order as b-a.
pairs=[(a,b) for a,b in product(range(-90,91),repeat=2) if 3*a==2*b]
assert all(2*(b-a)==a and 3*(b-a)==b for a,b in pairs)
print("453 compatible local orders",len(pairs))
