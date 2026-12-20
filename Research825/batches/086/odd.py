"""ID 485. Check the divisor restriction independently of group enumeration."""
from math import isqrt
B=100000
sigma=[0]*(B+1)
for d in range(1,B+1):
    for u in range(d,B+1,d):
        sigma[u]+=d
prime=[p for p in range(3,B+1,2) if sigma[p]==p+1]
ok={x*x for x in range(1,isqrt(B)+1,2)}
for p in prime:
    if p%4!=1:continue
    for x in range(1,isqrt(B//p)+1,2):
        y=x
        while y%p==0:y//=p
        if isqrt(x//y)**2==x//y:ok.add(p*x*x)
assert ok=={u for u in range(1,B+1,2) if sigma[u]%4}
print(len(ok),'admissible of',B//2)
