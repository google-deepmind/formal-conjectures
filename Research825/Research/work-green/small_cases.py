"""Finite certificates for Green 2, 4, 5 (SL2), and 16. Standard Python 3."""
from itertools import combinations, permutations, product
from math import factorial
from json import dumps


def maximum(base, conflicts):
    """Constraint masks are nonempty forbidden subsets. Maximize by branching."""
    masks = tuple(sorted({sum(1 << x for x in set(c)) for c in conflicts}, key=lambda z: z.bit_count()))
    incident = [[m for m in masks if m >> i & 1] for i in range(len(base))]
    incumbent = 0

    def go(taken, avail):
        nonlocal incumbent
        if taken.bit_count() > incumbent.bit_count():
            incumbent = taken
        while taken.bit_count() + avail.bit_count() > incumbent.bit_count():
            bit = avail & -avail
            avail ^= bit
            chosen = taken | bit
            allowed = avail
            for m in incident[bit.bit_length() - 1]:
                unmet = m & ~chosen
                if not unmet:
                    break
                if unmet & (unmet - 1) == 0:
                    allowed &= ~unmet
            else:
                go(chosen, allowed)

    go(0, (1 << len(base)) - 1)
    assert all(incumbent & m != m for m in masks)
    return [v for i, v in enumerate(base) if (incumbent >> i) & 1]


def product_free(group, mul):
    index = {x: i for i, x in enumerate(group)}
    triples = ((index[x], index[y], index[mul(x, y)]) for x in group for y in group)
    s = maximum(group, triples)
    assert all(mul(x,y) not in s for x in s for y in s)
    assert len(s) * 2 <= len(group)
    return dict(order=len(group), size=len(s), witness=s)


def alternating(n):
    def even(g):
        return sum(g[i] > g[j] for i,j in combinations(range(n), 2)) % 2 == 0
    group = [g for g in permutations(range(n)) if even(g)]
    assert len(group) == factorial(n) // (2 if n > 1 else 1)
    return product_free(group, lambda g,h: tuple(g[i] for i in h))


def sl2(p):
    def mul(g,h):
        a,b,c,d = g
        e,f,r,s = h
        return tuple(v % p for v in (a*e+b*r, a*f+b*s, c*e+d*r, c*f+d*s))
    group = [(a,b,c,d) for a,b,c,d in product(range(p),repeat=4) if (a*d-b*c)%p == 1]
    assert len(group) == p*(p*p-1)
    return product_free(group, mul)


def solution_free(n):
    constraints = ((a,b,c,d) for a,b,c,d in permutations(range(n),4) if a+3*b == 2*(c+d))
    # Shifting each argument by one increases both sides by four.
    s = maximum(range(1,n+1), constraints)
    assert all(x+3*y != 2*(z+w) for x,y,z,w in permutations(s,4))
    return dict(n=n, size=len(s), witness=s)


def avoid(base):
    return maximum(base, ((i,j) for i,j in combinations(range(len(base)),2) if base[i]+base[j] in base))


def sparse_test():
    # Exhaust all nonempty subsets of [-5,5]. Independent reference by enumeration.
    cases = 0
    distribution = {}
    for n in range(1,12):
        hist = {}
        for a in combinations(range(-5,6),n):
            cases += 1
            r = len(avoid(a))
            expected = next(k for k in range(n,0,-1) if any(
                all(x+y not in a for x,y in combinations(s,2)) for s in combinations(a,k)))
            assert r == expected
            hist[r] = hist.get(r,0)+1
        distribution[n] = hist
    assert cases == 2047
    return dict(cases=cases, histogram_by_n_then_maximum=distribution)


if __name__ == '__main__':
    print(dumps(dict(
        green2=sparse_test(),
        green4={n: alternating(n) for n in range(6)},
        green5_sl2={p: sl2(p) for p in (2,3)},
        green16=[solution_free(n) for n in range(1,26)]), indent=2))
