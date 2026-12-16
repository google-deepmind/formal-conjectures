"""ID 302. Exhaustive strict abc hits at epsilon=1/2 without a length-X array."""
from math import gcd, isqrt

X = 10**8
Y = 1
while (Y+1)**9 < X**4:
    Y += 1
assert Y**9 < X**4 <= (Y+1)**9
primes = [p for p in range(2, max(Y,isqrt(X))+1)
          if all(p % q for q in range(2,isqrt(p)+1))]
groups = {}

def grow(n,r,start):
    groups.setdefault(r,[]).append(n)
    for i in range(start,len(primes)):
        p = primes[i]
        if r*p > Y or n*p > X:
            break
        v = n*p
        while v <= X:
            grow(v,r*p,i+1)
            v *= p

def within(n,budget):
    # Return rad(n) or zero when rad(n) exceeds budget.
    d = 1
    for p in primes:
        if p > budget:
            break
        if p*p > n:
            break
        if n%p == 0:
            d *= p
            budget //= p
            while n%p == 0:
                n //= p
    return d*n if n <= budget else 0

def upper(c):
    # largest integer R with R^3 < c^2
    low, high = 0,1
    while high**3 < c*c:
        high *= 2
    while high-low > 1:
        mid = (low+high)//2
        if mid**3 < c*c:
            low = mid
        else:
            high = mid
    return low

grow(1,1,0)
top = upper(X)
hits = set()
pairs = 0
for r,xs in groups.items():
    for s in range(r+1,Y//r+1):
        if s not in groups or gcd(r,s) != 1:
            continue
        budget = top//(r*s)
        if budget <= s:
            continue
        for x in xs:
            for y in groups[s]:
                pairs += 1
                for z in (x+y,abs(x-y)):
                    c = max(x,y,z)
                    if c > X or z <= s:
                        continue
                    w = within(z,budget)
                    if w > s and (r*s*w)**3 < c*c:
                        a,b,h = sorted((x,y,z))
                        assert a+b == h == c and gcd(a,b) == 1
                        assert (a,b,c) not in hits
                        hits.add((a,b,c))
print("X,Y,numbers,pairs", X,Y,sum(map(len,groups.values())),pairs)
def radical(n):
    rad = 1
    f = 2
    while f*f <= n:
        if n%f == 0:
            rad *= f
            while n%f == 0:
                n //= f
        f += 1
    return rad*n

for a,b,c in sorted(hits,key=lambda t:t[-1]):
    R = radical(a)*radical(b)*radical(c)
    assert R**3 < c*c
    print(a,b,c,R)
print("ordered hits",2*len(hits))
N = 2000
rad = [0]+[radical(n) for n in range(1,N+1)]
assert {(a,c-a,c) for c in range(2,N+1) for a in range(1,c//2+1)
        if gcd(a,c)==1 and (rad[a]*rad[c-a]*rad[c])**3 < c*c} == {
            t for t in hits if t[-1]<=N}
assert upper(8)==3 and upper(9)==4
print("strict endpoints and direct comparison through",N,"passed")
