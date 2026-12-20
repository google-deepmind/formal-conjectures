"""Count unit necklaces directly by rotations and complement, then via totients."""
from math import gcd
from sympy import primerange, totient, isprime
def direct(p):
    M=(1<<p)-1
    seen=bytearray(M)
    count=bad=0
    for x in range(1,M):
        if seen[x]:continue
        y=x
        for _ in range(p):
            assert not seen[y] and not seen[M-y]
            seen[y]=seen[M-y]=1
            y=(y<<1)%M
        assert y==x
        if gcd(x,M)==1:count+=1
        else:bad+=1
    assert (count+bad)*2*p==M-1
    return count,bad
for p in primerange(3,62):
    M=(1<<p)-1
    u=int(totient(M))
    assert u%(2*p)==0
    count=u//(2*p)
    bad=(M-1-u)//(2*p)
    if p<=19:assert direct(p)==(count,bad)
    assert bool(count%2)==isprime(M)
    if bad:
        assert bad%2==1 and (2*p*bad+2)**2>=4*M
    print('515',p,count,bad)
