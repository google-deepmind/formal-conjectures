"""Green 27. Deterministic exact search using only the Python standard library."""
from itertools import combinations, combinations_with_replacement
from collections import Counter
from math import comb

def nus(A,p):
    return min(Counter((a+b)%p for a,b in combinations_with_replacement(A,2)).values()) >= 2

def affine_key(A,p):
    # All affine images containing 0 and 1.
    return min(tuple(sorted((x-u)*pow((v-u)%p,-1,p)%p for x in A))
               for u in A for v in A if u!=v)

def minimum(p):
    # A diagonal collision implies a nonconstant 3-term progression.
    # Normalize it to 0,1,2. Keep the sum support and multiplicity-one mask.
    full = (1<<p)-1
    def add(mask,support,one,x):
        mask |= 1<<x
        added = ((mask<<x) | (mask>>(p-x))) & full
        return mask,support|added,(one & ~added)|(added & ~support)

    def visit(start,k,mask,support,one):
        nonlocal leaves
        if not k:
            leaves+=1
            if not one:
                A = tuple(x for x in range(p) if mask>>x&1)
                assert nus(A,p)
                found.add(affine_key(A,p))
            return
        for x in range(start,p-k+1):
            visit(x+1,k-1,*add(mask,support,one,x))

    init = (0,0,0)
    for x in range(3):
        init = add(*init,x)
    found = set()
    for k in range(3,p+1):
        leaves = 0
        visit(3,k-3,*init)
        assert leaves==comb(p-3,k-3)
        if found:
            return k,found

def seeds(p,m):
    # Optimize among all full sumsets B+B and all weakly ternary-balanced seeds.
    best = [p,p]
    witnesses = [tuple(range(p)),tuple(range(p))]
    for k in range(2,p+1):
        if 2*k-1 >= best[1]:
            break  # Cauchy-Davenport excludes a strict improvement in either value
        for extra in combinations(range(2,p),k-2):
            B = (0,1)+extra
            A = {(x+y)%p for x,y in combinations_with_replacement(B,2)}
            n = len(A)
            if n>=best[1] or not nus(A,p):
                continue
            assert n>=m
            if n<best[0]:
                best[0],witnesses[0] = n,B
            counts = Counter((x+y+z)%p for x,y,z in combinations_with_replacement(B,3))
            if all(counts[(3*x)%p]>=2 for x in B):
                best[1],witnesses[1] = n,B
    assert m<=best[0]<=best[1]
    return best,witnesses

def ranks(A,p):
    from fractions import Fraction
    n = len(A)
    pairs = {}
    rows = []
    for i,j in combinations_with_replacement(range(n),2):
        v = [int(i==k)+int(j==k) for k in range(n)]
        key = (A[i]+A[j])%p
        if key in pairs:
            rows.append([x-y for x,y in zip(v,pairs[key])])
        else:
            pairs[key] = v

    def rank(q):
        pivots = {}
        for v in rows:
            w = v[:] if q else list(map(Fraction,v))
            for i in range(n):
                if not w[i]:
                    continue
                if i not in pivots:
                    pivots[i] = ([(x*pow(w[i],-1,q))%q for x in w] if q
                                  else [x/w[i] for x in w])
                    break
                w = [x-w[i]*y for x,y in zip(w,pivots[i])]
                if q:
                    w = [x%q for x in w]
        return len(pivots)
    assert rank(0)==n-1
    assert rank(p)<=n-2
    return n-rank(p)

if __name__=="__main__":
    for p in (3,5,7,11,13,17,19,23,29,31):
        m,orbits = minimum(p)
        print("Green27 p, m, orbits, example",p,m,len(orbits),min(orbits),flush=True)
        print('  modular nullity distribution',dict(Counter(ranks(A,p) for A in sorted(orbits))), flush=True)
        if 3<p<=23:
            b,w = seeds(p,m)
            print("  sumset and ternary minima",b,"seeds",w,flush=True)
