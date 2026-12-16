"""ID 305: exact Bernoulli and local-factor replay, then density enclosures."""
from fractions import Fraction as Q
from math import gcd, comb, lcm

def prime_divisors(n):
    d = 2
    while d*d <= n:
        if n%d == 0:
            yield d
            while n%d == 0:
                n //= d
        d += 1
    if n > 1:
        yield n

def factors(n):
    u = v = 1
    for p in prime_divisors(n):
        if (n-1) % (p-1) == 0:
            u *= p
            if (n//p-1) % p == 0:
                v *= p
    return u, v

B = [Q(1)]
for n in range(2, 402):
    # Compute usual Bernoulli numbers and flip B1 to the positive convention.
    B.append(-sum(comb(n,k)*B[k] for k in range(n-1))/n)
    z = -B[-1] if n == 2 else B[-1]
    u,v = factors(n)
    g = gcd(n*z.numerator + z.denominator, n*n)
    assert g == (u*v if n%2 else 4 if n == 2 else 1)
print("305: direct Bernoulli test 2..401")

Y = 101
primes = [p for p in range(3,Y+1,2) if next(prime_divisors(p))==p]
period = lcm(*(p*p*(p-1) for p in primes))
counts = [0,0,0]
def sieve(start, P, L, sign):
    counts[0] += 1
    counts[1] += sign * 2 * (period//(P*L))
    counts[2] += sign * 2 * (period//(P*P*L))
    for j in range(start,len(primes)):
        p = primes[j]
        if gcd(P,p-1) == 1: # p is larger than all previously selected primes
            sieve(j+1,P*p,lcm(L,p-1),-sign)

# Exclude empty set, whose conditional mass among odds is 1.
for j,p in enumerate(primes):
    sieve(j+1,p,p-1,-1)
print("compatible nonempty subsets",counts[0])
N = 1000000
s = bytearray([1])*(N+1)
for p in range(2,1001):
    if s[p]:
        s[p*p::p] = bytes((N-p*p)//p+1)
scale = 10**12
for i in [1,2]:
    upper = 1+Q(counts[i], period)
    tail_units = sum((2*scale-1)//(p**i*(p-1))+1
                     for p in range(Y+2,N,2) if s[p])
    lower = upper - Q(tail_units,scale) - Q(1,i*(N-2)**i)
    print("G=1" if i==1 else "squarefree G", "millionths",
          int(lower*10**6), int(upper*10**6)+1)

stats = [0,0,0]
for n in range(3,N,2):
    if s[n]:
        continue
    u,v = factors(n)
    stats[0] += 1
    stats[1] += (u==1)
    stats[2] += (v==1)
    assert u*v != n*n
print("odd composites, G=1, G squarefree below 10^6:",stats)
