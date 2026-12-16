"""ID 306. Integer upper certificates for a small largest-prime cofactor.
All discarded stars are vertex-disjoint. No statistical assumptions."""
from math import isqrt, prod

D = (5,7,13,17,19)
B, A, SCALE = 10**6, 50000, 10**12
assert prod(D) == 146965
assert 10**3 < 2**10 and 3*785660 == 10*235698
assert 2**19 < B

def up(p):
    return (SCALE+p-1)//p

def allowed(k,p):
    return pow(k*(k-4),(p-1)//2,p) == 1 or (k-4+8*p) % (p*p) == 0

# Cross-check the lift including the requirement that q != 1 modulo p.
for p in (3,5,7,11,13,17,19,23,29,31,37,41):
    residues = {((p-q)*pow(q*q*(q-1),-1,p*p))%(p*p)
                for q in range(p*p) if q%p not in (0,1)}
    assert residues == {k for k in range(p*p) if allowed(k,p)}

sieve = bytearray([1])*(B+1)
for p in range(2,isqrt(B)+1):
    if sieve[p]:
        sieve[p*p::p] = bytes((B-p*p)//p+1)
P = [p for p in range(3,B) if sieve[p] and p not in D
     and all((p-1)%d and (d-1)%p for d in D)]
short = [p for p in P if p<A]
long = [p for p in P if p>=A]
weights = {p:up(p) for p in P}
tail = sum(up(p) for p in D)+up(721282)+(785660//19)*up(B)
loose = sum(weights[p] for p in long)

def star_bound(k):
    V = {p for p in short if allowed(k,p)}
    total = sum(weights[p] for p in V)
    for p in short:
        if p > 500:
            break
        if p not in V:
            continue
        V.remove(p)
        leaves = 0
        for r in range(2*p+1,A,2*p):
            if r in V:
                leaves += weights[r]
                V.remove(r)
        total -= min(weights[p],leaves)
    return total

survivors = []
refined = 0
for k in range(1,1000001):
    if not all(allowed(k,p) for p in D):
        continue
    base = tail + star_bound(k)
    total = base + loose
    if total >= SCALE:
        refined += 1
        total = base + sum(weights[p] for p in long if allowed(k,p))
    survivors.append((total,k))
    assert total < SCALE, (k,total)
print("lift checks",12,"primes, selected primes",len(short),len(long))
print("k through 1000000: D-compatible",len(survivors),"refined",refined)
print("first",survivors[0],"worst certified upper numerator and k",max(survivors),"scale",SCALE)
# For 146965 | n, all further prime divisors are odd and at least 23.
assert prod(D)*23**14 > 10**24
assert sum(up(p) for p in D)+sum(up(23+2*i) for i in range(13)) < SCALE
