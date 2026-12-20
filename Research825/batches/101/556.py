"""ID 556. All power tests use integers, with no probable-prime acceptance."""
from math import gcd, isqrt, lcm

def prime(q):
    return q >= 2 and all(q % i for i in range(2, isqrt(q)+1))

hits = []
for n in range(2, 513):
    N = 3 * 2**n + 1
    if pow(2,N-1,N) != 1:
        assert n > 18 or not prime(N)
        continue
    a = next(a for a in range(2,100) if pow(a,(N-1)//2,N) == N-1)
    if n <= 18:
        assert prime(N)
    hits.append((n,a))
print("556 primes (index, Proth base)", hits)

B = 28
t = 4
H = lcm(*range(1,t))
small = [p for p in range(3,B+1) if prime(p)]
D = lcm(*(p-1 for p in small))
n0 = D*53520
assert D == 7920 and n0%(D*H)==0
blocks = [[307,619,2389],[1021,10267],[523,19441],[3187,20743]]
qs = sum(blocks,[])
assert len(set(qs)) == len(qs) and all(q>B and prime(q) for q in qs)
period = lcm(D*H, *(q-1 for q in qs))
def T(n,q):
    return (3*pow(2,n,q)+1)%q
for j,row in enumerate(blocks):
    assert all(T(n0+j*D,q)==0 and period%(q-1)==0 for q in row)
    for k in (0,1,2,10**18):
        n = n0+j*D+k*period
        assert all(T(n,p)==4%p for p in small)
        assert all(T(n,q)==0 for q in row)
        for h in range(1,t-j):
            assert gcd(T(n,2**(h*D)-1),2**(h*D)-1)==1
print("556 block start, step, period", n0,D,period)
