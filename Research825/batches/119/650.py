"""Finite audit of the model-table transport used in 650.md."""
from itertools import permutations, product
from math import factorial

def transport(s, p):
    flag, c, P, f = s
    out = [None]*len(p)
    for i, j in enumerate(p):
        out[j] = p[f[i]]
    return flag, p[c], sum(1 << p[i] for i in range(len(p)) if P >> i & 1), tuple(out)

def cycles(p):
    seen = set()
    for i in range(len(p)):
        if i not in seen:
            k = 0
            while i not in seen:
                k += 1
                seen.add(i)
                i = p[i]
            yield k

def fixed(p):
    lens = list(cycles(p))
    # A Boolean, a fixed point, a union of cycles and an equivariant map.
    z = 2*lens.count(1)*2**len(lens)
    for k in lens:
        z *= sum(j for j in lens if k % j == 0)
    return z

for n in range(1,6):
    X = range(n)
    group = list(permutations(X))
    seen = set()
    classes = 0
    for s in product(range(2),X,range(1<<n),product(X,repeat=n)):
        if s in seen:
            continue
        orbit = {transport(s,p) for p in group}
        assert s in orbit and seen.isdisjoint(orbit)
        seen.update(orbit)
        classes += 1
    assert len(seen) == 2*n*(1<<n)*n**n
    assert classes*factorial(n) == sum(map(fixed,group))
    print(650, 'size',n,'labelled',len(seen),'isomorphism classes',classes)
