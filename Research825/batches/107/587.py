from math import gcd,isqrt
def prime(p):return p>1 and all(p%d for d in range(2,isqrt(p)+1))
def periods(p):
    x=2
    for a in range(1,p):
        if x==1:break
        x=2*x%p
    u,v=0,1
    for b in range(1,2*p+3):
        u,v=v,(u+v)%p
        if u==0:break
    assert x==1 and u==0
    return a,b
data={p:periods(p) for p in range(3,1001,2) if p!=5 and prime(p)}
bad=[p for p,(a,b) in data.items() if 2%gcd(a,b)]
assert 11 in bad and 3 not in bad and 7 not in bad
pairs=[(p,q) for p,(a,b) in data.items() for q,(c,d) in data.items()
       if p<q and p not in bad and q not in bad and
       (2%gcd(a,d) or 2%gcd(c,b) or c%p==0 or d%p==0 or a%q==0 or b%q==0)]
assert (3,7) in pairs
assert all(p%5 in [1,4] for p in bad)
print(587,len(data),len(bad),len(pairs),data[3],data[7],data[11],bad[:8])
