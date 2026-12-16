"""ID 360. Integer and rational certificate conditional on two published inputs."""
from fractions import Fraction as F
from math import ceil

def logs(x):
    z = F(x-1,x+1)
    lo = 2*sum(z**i/i for i in range(1,241,2))
    return lo, lo+2*z**241/(241*(1-z*z))

a,b = logs(2)
c,d = logs(3)
D = F(317,200)
assert d < D*a
G = sum(D**i for i in range(101))
assert G < 2**68
H = 2438425051595107335801557824
assert H > 2**69

def gap(K):
    # Positive p*log(2)-k*log(3), with 0<k<K.
    l,r,u,v = 1,1,2,1
    while r+v < K:
        if (l+u)*b < (r+v)*c:
            l,r = l+u,r+v
        else:
            assert (l+u)*a > (r+v)*d
            u,v = l+u,r+v
    assert u*r-v*l == 1 and l*b < r*c and u*a > v*d
    print("Farey", K, (l,r), (u,v))
    return u*a-v*d

assert gap(H)*(2**98-1) > 101
assert 98*G < 4*10**22
assert gap(4*10**22)*(2**88-1) > 101
A,B = 27444133206411171953,205632218873398596256
assert gap(A)*2**71 > 63+F(38,2**17)
assert gap(B)*2**71 > 8+F(93,2**17)

def pairs(N,s):
    # Exclude two consecutive rises totaling > N+s for every odd n<2^N.
    w = s+1
    bits = 3*N+w
    M = 1<<bits
    u = 1
    tests = 0
    for k in range(1,N+1):
        u = (u+((-u*M)%3)*M)//3
        t = N-k
        j = t+w

        word = format(u,'0%db'%bits)[::-1]
        top = (u>>t)&((1<<w)-1)
        for block in (top, (top+1)%(1<<w)):
            pattern = format(block,'0%db'%w)[::-1]
            i = word.find(pattern,t+1,t+2*N+w)
            while i>=0:
                ell = i-t
                tests += 1
                residue = (u-(u<<ell))&((1<<(ell+j))-1)
                assert residue > 1<<t, (N,k,ell,residue)
                i = word.find(pattern,i+1,t+2*N+w)
    print("pair bound",N,N+s,"candidates",tests)

s = 28
y = [F(88)]
for _ in range(11):
    x = y[-1]
    y.extend([D*x,x+(D-1)*(ceil(x)+s)])
while len(y)<101:
    y.append(D*y[-1])
assert all(u<v for u,v in zip(y,y[1:]))
for q,lim in [(1,B),(9,A),(64,49988477)]:
    cap = sum(y[:102-q])+(q-1)*y[0]
    print(q,int(cap),lim)
    assert cap < lim
for x in y[:22:2]:
    pairs(ceil(x),s)
assert gap(49988477)*2**71 > 101
