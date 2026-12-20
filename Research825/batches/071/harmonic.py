"""IDs 407 and 408. Python 3.10+, standard library only."""
from fractions import Fraction
from math import comb, isqrt

def tree(p, K):
    # Newton forward differences of complete unit blocks modulo p^K.
    M = p**K
    rows = [sum(pow(p*x+r, -1, M) for r in range(1, p)) % M for x in range(K)]
    coeff = []
    while rows:
        coeff.append(rows[0])
        rows = [(b-a) % M for a,b in zip(rows, rows[1:])]
    assert all(c % (p**j) == 0 for j,c in enumerate(coeff))
    seen = []
    level = [(0, 0)]
    for depth in range(1, K+1):
        next_level = []
        for m,h in level:
            assert h % p == 0
            value = (h//p + sum(c*comb(m,j+1) for j,c in enumerate(coeff))) % M
            for r in range(p):
                if r:
                    value = (value + pow(p*m+r, -1, M)) % M
                if value % p == 0 and p*m+r:
                    next_level.append((p*m+r,value))
        if not next_level:
            return seen, depth
        seen.extend(n for n,v in next_level)
        level = next_level
        M //= p
    raise ArithmeticError("increase K, final level nonempty")

def harmonic_test(p):
    M = p**3
    h = [0]
    for r in range(1,p):
        h.append((h[-1]+pow(r,-1,M)) % M)
    assert h[-1] % (p*p) == 0
    target = -(h[-1] // (p*p)) % p
    vals = {x % p for x in h[1:-1]}
    return (0 not in vals, target not in vals | {0})

if __name__ == '__main__':
    direct = [Fraction(0)]
    for j in range(1,1501):
        direct.append(direct[-1]+Fraction(1,j))
    for p in (2,3,5,7,11,13,17,19,23,29,31):
        seq, empty = tree(p, 40)
        assert [x for x in seq if x<=1500] == [
            j for j in range(1,1501) if direct[j].numerator % p == 0]
        if p>=5:
            assert (len(seq)==3) == all(harmonic_test(p))
        print(p, len(seq), empty, max(seq,default=None))
    primes = [n for n in range(5,5001) if all(n%k for k in range(2,isqrt(n)+1))]
    tests = {p:harmonic_test(p) for p in primes}
    print('primes, first filter only (including full passes), harmonic:',len(primes),
          sum(v[0] for v in tests.values()),sum(all(v) for v in tests.values()))
    print('first false positives:',[p for p,v in tests.items() if v==(True,False)][:8])
