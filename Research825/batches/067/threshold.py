"""ID 389. Tiny exhaustive consistency checks of the unique transcript."""
from math import isqrt, prod
from collections import Counter

def prime(n):
    return n >= 2 and all(n%d for d in range(2,isqrt(n)+1))

def factors(n):
    fs = []
    for q in range(2,n+1):
        while n%q == 0:
            fs.append(q)
            n //= q
        if n == 1:
            break
    return tuple(fs)

def exact_order(g,p,d,fs):
    return (0 < d < p and tuple(sorted(fs)) == fs
            and all(map(prime,fs)) and prod(fs) == d
            and pow(g,d,p) == 1 and all(pow(g,d//q,p)!=1 for q in fs))

def valid(g,h,p):
    return prime(p) and 0<g<p and 0<h<p

def least(query,p):
    low, high = -1,p-1
    while high-low>1:
        mid=(low+high)//2
        if query(mid):
            high=mid
        else:
            low=mid
    return high

counts = Counter()
for p in range(48):
    for g in range(p+2):
        for h in range(p+2):
            if not valid(g,h,p):
                counts['invalid'] += 1
                continue
            d, = [d for d in range(1,p) if exact_order(g,p,d,factors(d))]
            candidates = [i for i in range(d) if pow(g,i,p)==h]
            if pow(h,d,p) != 1:
                assert not candidates
                counts['outside'] += 1
                x = p-1
            else:
                x, = candidates
                counts['inside'] += 1
            hits = [i for i in range(2*p+1) if pow(g,i,p)==h]
            def ask(k):
                return any(i<=k for i in hits)
            assert least(ask,p) == x
            for k in range(2*p+1):
                ans = bool(candidates) and x<=k
                assert ans == ask(k)
                counts['yes' if ans else 'no'] += 1
            if (h*g)%p==1:
                assert x+1 == d
print('389',sorted(counts.items()))
