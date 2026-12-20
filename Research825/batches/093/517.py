"""Leading residues of Catalan-Mersenne differences, using exact integers."""
from math import gcd

def check(b,depth):
    u=2**b-1
    assert (u-1)%b==0
    assert gcd(u,2*b)==1
    # Residue of c_j - 1 at fixed precision, j the index of u.
    m=u**(depth+1)
    x=u-1
    inv=pow(b,-1,m)
    for k in range(1,depth+1):
        # (1+u)^m = 1 mod m by repeated binomial expansion.
        x=(2*pow(1+u,(x*inv)%m,m)-2)%m
        assert (pow(b,k)*x+(2*u)**k)%u**(k+1)==0
        assert gcd(x,u**(k+1))==u**k
        if k==1:
            assert x==(pow(2,u,m)-2)%m
    print("517 predecessor",b,"depth",depth,"last normalized digit",x//u**depth)

for b in (2,3,7,127):
    check(b,12)
# Shift the seed, leaving the adjacent divisibility invariant in place.
check(11,12)
check(13,12)
assert 2**11-1==23*89
assert all(8191%j for j in range(2,91))
assert (2**8191-1)%338193759479==0
print("517 shifted prime seed 13, prime successor 8191, composite next term")
