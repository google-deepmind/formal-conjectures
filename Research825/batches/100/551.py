"""One necessary congruence for a prime pair, using the base 2."""
from math import isqrt

def primes():
    x = 1
    while True:
        x += 1
        if all(x % d for d in range(2, isqrt(x)+1)):
            yield x

P = 1
passed = []
only = {(-1,): [], (1,): [], (-1, 1): []}
for n, p in enumerate(primes(), 1):
    P *= p
    if n < 2:
        continue
    e = 1 if P % 8 == 6 else -1
    E, K = P+1, P-1
    joint = (pow(2, P//2+1, E*K) + e*(3*P+1)) % (E*K) == 0
    failed = tuple(s for s in (-1, 1)
                   if (pow(2, (P+s-1)//2, P+s) - s*e) % (P+s))
    assert joint == (not failed)
    if failed:
        only[failed].append(n)
    else:
        passed.append(n)
        assert all(all(m%d for d in range(2,isqrt(m)+1)) for m in (E,K))
    if n == 180:
        break
print(551, "prime pair indices", passed)
for signs, ns in only.items():
    print(551, "failed signs", signs, len(ns), ns[:15])

# Certify all survivors using known factors of E-1 and K+1.
from math import gcd, prod
def certify(n, s):
    stream = primes()
    ps = [next(stream) for _ in range(n)]
    P = prod(ps)
    N = P+s
    # In the minus case work in the norm-one group from ID 550.
    def mul(z,w):
        a,b = z
        c,d = w
        return (a*c-3*b*d)%N, (a*d+b*c)%N
    def power(z,k):
        r = (1,0)
        while k:
            if k%2:
                r = mul(r,z)
            z = mul(z,z)
            k //= 2
        return r
    def visit(z, qs):
        if len(qs)==1:
            a,b = z
            assert power(z, qs[0]) == (1,0)
            if gcd(N,a-1,b)==1:
                found.setdefault(qs[0],t)
            return
        l,r = qs[:len(qs)//2],qs[len(qs)//2:]
        visit(power(z,prod(r)),l)
        visit(power(z,prod(l)),r)
    found = {}
    for t in range(1,100):
        if s==1:
            if gcd(N,t)>1:
                continue
            z = (t%N,0)
        else:
            if gcd(N,1+3*t*t)>1:
                continue
            u = pow(1+3*t*t,-1,N)
            z = ((1-3*t*t)*u%N, 2*t*u%N)
            assert mul(z,(z[0],-z[1]))==(1,0)
        visit(z,ps)
        if len(found)==n:
            break
    assert len(found)==n
    print(551, "certified index / sign / parameters", n, s, sorted(set(found.values())))
for s in (-1,1):
    for n in sorted(passed+only[(-s,)]):
        certify(n,s)
