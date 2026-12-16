"""ID 296. Frobenius and CRT certificate checks. Python standard library."""
from math import isqrt, comb
from fractions import Fraction
from functools import lru_cache

def prime(r):
    return r >= 2 and all(r%i for i in range(2,isqrt(r)+1))

@lru_cache(None)
def tables(r):
    assert prime(r) and 5 <= r <= 419 and 4*r < 41**2
    squares = {x*x % r for x in range(1,r)}
    trace = {}
    n = (r-1)//2
    terms = []
    for i in range((n+1)//2,2*n//3+1):
        a,b = 2*n-3*i, 2*i-n
        coeff = comb(n,i)*comb(n-i,a)*(-3)**a*(-2)**b % r
        assert coeff and i+a+b == n and 3*i+a == r-1
        terms.append((coeff,n-i))
    for k in range(2,r):
        values = [(x*x*x - 3*k*x - 2*k) % r for x in range(r)]
        tr = sum(-1 if y in squares else 1 for y in values if y)
        assert tr*tr <= 4*r
        assert tr % r == sum(c*pow(k,e,r) for c,e in terms) % r
        trace[k] = tr
    return trace

def certify(d):
    # Odd squarefree d. Allow 2 in the support even if unnecessary.
    assert d % 2 and all(d % (q*q) for q in range(2,isqrt(abs(d))+1))
    qs = [q for q in range(3,abs(d)+1,2) if d%q == 0 and prime(q)]
    zero, one = Fraction(1), Fraction(0)
    hits = [0]*10001
    rows = []
    for r in range(7,420,8):
        if not prime(r) or any(pow(q,(r-1)//2,r) != 1 for q in qs):
            continue
        assert pow(2,(r-1)//2,r) == 1 and pow(-1,(r-1)//2,r) == r-1
        trace = tables(r)
        witness = {}
        for t in range(1,r):
            k = (1 + 1728*pow(d*t*t,-1,r)) % r
            if k in trace and trace[k]:
                witness[t] = trace[k]
        fail = r-len(witness)
        assert 6*(fail-3) <= r-1
        rows.append((r,fail))
        for t in range(1,len(hits)):
            hits[t] += (t%r in witness)
        f = Fraction(fail,r)
        zero, one = zero*f, one*f+zero*(1-f)
    # Lemma 2.5 additionally handles r=p.
    print("d", d, "local (r, failures)", rows)
    print("uncovered CRT fraction", zero+one, "two hits among 1..10000", sum(n>=2 for n in hits))
    print("one-hit uncovered fraction",zero,"one hit among 1..10000",sum(n>=1 for n in hits))
    if d == -5:
        assert 1728+d*47**2 == -9317 and hits[47] >= 2
        print("j = -9317 has",hits[47],"witnesses")
    return zero+one

for d in [1,-1,5,-5,15,-15,35,-35,105,-105]:
    certify(d)
print("independent coefficient / point-count comparisons",sum(len(tables(r)) for r in range(7,420,8) if prime(r)))
