"""Local 086. Deterministic integer-only checks, no floating-point FFT."""
from math import isqrt
from collections import Counter


def primes(n):
    return [p for p in range(2,n+1) if all(p%d for d in range(2,isqrt(p)+1))]


def root(p):
    factors = []
    m = p-1
    for d in range(2,isqrt(m)+1):
        if m%d==0:
            factors.append(d)
            while m%d==0:
                m //= d
    if m>1:
        factors.append(m)
    return next(g for g in range(1,p) if all(pow(g,(p-1)//d,p)!=1 for d in factors))


def coverage(P):
    holes = {}
    last = []
    steps = 0
    for i,p in enumerate(P):
        g = root(p)
        logarithm = [-1]*p
        t = 1
        for e in range(p-1):
            logarithm[t] = e
            t = t*g%p
        assert t==1 and min(logarithm[1:])>=0
        mask = (1<<(p-1))-1
        seen = covered = 0
        for a in P[:i]:
            e = logarithm[a]
            seen |= 1<<e
            covered |= mask & ((seen<<e) | (seen>>(p-1-e)))
            steps += 1
            if covered==mask:
                last.append((p,a))
                break
        if covered!=mask:
            holes[p] = [x for x in range(1,p) if not (covered>>logarithm[x])&1]
        if p<500 or p in holes:
            direct = {a*b%p for a in P[:i] for b in P[:i]}
            assert sorted(set(range(1,p))-direct)==holes.get(p,[])
    print("086 prime count, last modulus, rotations",len(P),P[-1],steps)
    print("086 failing moduli and missing classes",holes)
    print("086 last 3 successful moduli and least common caps",last[-3:])


def dispersion(X):
    P = primes(2*X)
    A = [a for a in P if X//2 < a <= X]
    B = [b for b in P if X//4 < b <= X//2]
    K = len(A)*len(B)
    assert len({a*b for a in A for b in B})==K
    mass = defects = 0
    for p in P:
        if p<=X:
            continue
        r = Counter(a*b%p for a in A for b in B)
        assert not r[0]
        mass += p*sum(v*v for v in r.values())-K*K
        defects += sum(2*p*r[x]<K for x in range(1,p))
    assert mass<=5*X*X*K
    assert defects*K<=40*X**3
    print("086 dyadic X, pairs, additive dispersion, low-count classes",X,K,mass,defects)


def ratio_test():
    # 2^61 - 1 is prime by the Lucas-Lehmer criterion.
    p = (1<<61)-1
    s = 4
    for _ in range(59):
        s = (s*s-2)%p
    assert s==0
    H = 97
    E = set(primes(19))
    D = len(E).bit_length()
    assert H**(2*D)<p
    bad = {}
    for w in [1,2]:
        bad[w] = [r for r in primes(H) if r!=2 and
                  {r*x%p for x in E} & {w*x%p for x in E}]
        assert len(bad[w])<2*len(E)
    good = [r for r in primes(H) if r!=2 and r not in bad[1]+bad[2]]
    assert good
    print("086 ratio graph, bad primes for 1 and 2, first simultaneous success",bad,good[0])


if __name__=="__main__":
    assert __debug__
    coverage(primes(20000))
    for X in (50,100,200,400,800,1600):
        dispersion(X)
    ratio_test()
