"""ID 228. Check the encoding, local obstruction and finite square-part tails."""
from itertools import product, combinations_with_replacement
from collections import Counter
from math import isqrt


def classes(n):
    rows = {((b-a)**2, (c-a)**2, (b-c)**2)
            for a, b, c in product(range(n+1), repeat=3)}
    assert len(rows) == 1+3*n*(n+1)//2
    out = set()
    for (x,y,z), (u,v,w), (a,b,c) in combinations_with_replacement(rows, 3):
        A,C,L = sorted((x+u+a,y+v+b,z+w+c))
        B,r = divmod(A+C-L,2)
        D = A*C-B*B
        assert r == 0 and D >= 0
        if D:
            out.add((A,B,C))
    return out


def forbidden(A,B,C,p):
    return ((A*C-B*B) % p**2 != 0 and (A*C-B*B) % p == 0
            and pow(-A, (p-1)//2, p) == p-1)


def local(p):
    # Compare exact numerator over all residue triples modulo p squared.
    bad = sum(forbidden(A,B,C,p) for A,B,C in product(range(p*p),repeat=3))
    assert 2*bad == (p-1)**2 * p**3
    # Orthogonal isotropic vectors must vanish when -A is nonsquare.
    vectors = list(product(range(p),repeat=3))
    def dot(u,v):
        return sum(a*b for a,b in zip(u,v)) % p
    null = [v for v in vectors if v != (0,0,0) and dot(v,v)==0]
    for u in vectors:
        if pow(-dot(u,u), (p-1)//2, p) == p-1:
            assert all(dot(u,v) for v in null)
    return bad


if __name__ == '__main__':
    primes = (3,5,7)
    print('228 forbidden counts at 3, 5, 7', [local(p) for p in primes])
    totals = [0,3,40,214,830,2355,6141,13566,27369,51449,91630]
    for n,count in enumerate(totals):
        values = classes(n)
        assert len(values)==count
    assert all(not forbidden(*v,p) for v in values for p in primes)
    def square_part(D):
        return max(q for q in range(1,isqrt(D)+1) if D % (q*q)==0)
    part = {A*C-B*B for A,B,C in values}
    lookup = {d:square_part(d) for d in part}
    hist = Counter(lookup[A*C-B*B] for A,B,C in values)
    print('228 n=10, total, square part greater than 1, 2, 4, 8, 16, 32',
          count, [sum(v for q,v in hist.items() if q>t) for t in (1,2,4,8,16,32)])
