"""Reproduce the two direct counts and the mod-three Sidon construction."""
from itertools import product
from collections import Counter

def weight(triple):
    c = Counter()
    for i, t in enumerate(triple, 1):
        c[t] += i
    return tuple(sorted(c.items()))

def check(A):
    m = len(A)
    seen = {}
    signed = Counter()
    for x, y, z in product(A, repeat=3):
        value = x + 2*y + 3*z
        label = weight((x,y,z))
        assert seen.setdefault(value, label) == label
        signed[x + 2*y - 3*z] += 1
    assert len(seen) == m**3 - m*(m-1)//2
    assert signed.pop(0) == m and len(signed) == m**3-m
    assert all(v == 1 for v in signed.values())
    L = max(A)-min(A)
    D = 6*L-len(signed)
    # Rational, squared form of the Fourier deficit estimate, when nonvacuous.
    if L:
        lhs = 12*(L**2//4) - L*D
        assert lhs <= 0 or lhs**2 <= 192*L**2*(D+m)**2
    return len(seen), len(signed)

def square(a, f):
    # Reduction by a monic polynomial with lower coefficients f, constant first.
    d = len(a)
    out = [0]*(2*d)
    for i, x in enumerate(a):
        for j, y in enumerate(a):
            out[i+j] += x*y
    for i in reversed(range(d, 2*d)):
        for j, c in enumerate(f):
            out[i-d+j] -= out[i]*c
    return tuple(x%3 for x in out[:d])

if not __debug__:
    raise RuntimeError('Assertions required')
for f in [[0],[1,0],[1,2,0],[2,1,0,0]]:
    d = len(f)
    words = [a + square(a, f) for a in product(range(3), repeat=d)]
    diffs = {tuple((x-y)%3 for x,y in zip(a,b)) for a in words for b in words if a != b}
    assert len(diffs) == len(words)*(len(words)-1)
    A = [1+sum(x*13**i for i,x in enumerate(a)) for a in words]
    assert len(A)==len(set(A))==3**d and max(A)<=169**d
    print('degree', d, 'size', len(A), 'max', max(A), 'weighted totals, signed nonzero totals', *check(A))

# Every subset of [1,15]. Classification by coefficient patterns versus signed injectivity.
totals=[0]*16
for mask in range(1,1<<15):
    A=[i+1 for i in range(15) if (mask>>i)&1]
    m=len(A)
    sums={x+2*y+3*z for x,y,z in product(A,repeat=3)}
    signed={x+2*y-3*z for x,y,z in product(A,repeat=3)}
    free = len(sums)==m**3-m*(m-1)//2
    assert free == (len(signed)==m**3-m+1)
    if free:
        check(A)
        totals[max(A)]=max(totals[max(A)],m)
for i in range(1,16):
    totals[i]=max(totals[i],totals[i-1])
print('g(1)..g(15)',totals[1:])
