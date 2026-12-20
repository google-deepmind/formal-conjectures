"""Exact tests of the exclusions in 620.md. Standard Python, no prime table needed."""
from fractions import Fraction as Q

def block(p,e):
    return (p**(e+1)-1)//(p-1)

def v2(n):
    return (n & -n).bit_length()-1

# Cross-check the candidate Mersenne divisor up to 256 bits.
only=[]
for t in range(1,256):
    d=2**(t+1)-1
    while d%3==0:d//=3
    while d%5==0:d//=5
    if d==1:only.append(t)
assert only==[1,3]

A=Q(7,4)*Q(40,27)*Q(15,8)*Q(6,5)
B=Q(3,2)*Q(40,27)*Q(15,8)*Q(6,5)*Q(4,3)
C=Q(3,2)*Q(13,9)*Q(6,5)*Q(3,2)*Q(4,3)
D=Q(3,2)*Q(4,3)*Q(6,5)*Q(15,8)*Q(4,3)
assert min(A,B,C,D)>5
print(620,'index thresholds',A,B,C,D)

# Test the conditions without factoring large iterated divisor sums.
tested=0
for u in range(65):
    for v in range(65):
        if not (u%2 or v%2):continue
        odd=3**u*5**v
        z=block(3,u)*block(5,v)
        t=v2(z)
        if (5*odd)%block(2,t):continue
        assert t in (1,3) and u>=1
        for a in range(33):
            n=(1<<a)*odd
            m=block(2,a)*z
            tested+=1
            if a==0:
                assert m%3==0 or m%5==0
                continue
            if v%2:
                assert m%6==0
                r=24 if u==1 else 6
            else:
                assert u%4==3
                r=120 if a==1 else 40
            assert m%r==0
            assert m*sum(d for d in range(1,r+1) if r%d==0)>5*n*r
print(620,'survivors of first divisibility filter checked',tested)

# Independent exhaustive divisor sieve with direct checks at the endpoints.
N=300000
def sieve(n):
    s=[0]*(n+1)
    for d in range(1,n+1):
        for j in range(d,n+1,d):s[j]+=d
    return s
s=sieve(max(sieve(N)))
assert s[1]==1 and s[6]==12 and s[s[8]]==24 and s[s[21]]==63
assert all(s[s[n]]!=5*n for n in range(1,N+1))
print(620,'no witness through',N,'max intermediate',len(s)-1)
