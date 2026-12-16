"""346. Shift-count audit and a composite prefix with no fixed prime."""
from math import gcd,isqrt,prod

def primes(N):
    s=bytearray([1])*(N+1)
    s[:2]=bytes(2)
    for i in range(2,isqrt(N)+1):
        if s[i]:
            s[i*i::i]=bytes((N-i*i)//i+1)
    return [i for i in range(2,N+1) if s[i]]

for t in (8,16,32):
    M=t**3
    P=primes(t**3)
    counts=[0]*M
    for m in range(1,t):
        u=(m*t)**3
        s=bytearray([1])*M
        for p in P:
            if p*p>=u+M:
                break
            j=max((-u)%p,p*p-u)
            s[j::p]=bytes(len(s[j::p]))
        for h in range(M):
            if s[h]:
                assert h%2
                counts[h]+=1
    assert all(counts[j**3]==0 for j in range(1,t,2))
    print("346 reduced-class experiment",t,sum(counts),M//2,counts[1],counts[3],max(counts))

# Exact checks at actual large scales, without claims of primality.
for e in [1024,2048,4096]:
    t=2**e
    assert 3*(3*e+2)**3 < 2**(3*e*32//1000)
    for m in (1,2,17,t-1):
        z=m*t
        assert z**3+1==(z+1)*(z*z-z+1)
        assert z*z-z+1>1

P=primes(5000)
W=prod(p for p in P if p<=97)
a=1
D=W
cert=[]
for p in P:
    if p<=97 or p%3!=2:
        continue
    r=pow(-3,pow(3,-1,p-1),p)
    assert (r**3+3)%p==0
    j=len(cert)
    a+=D*(((r-W*j-a)*pow(D,-1,p))%p)
    D*=p
    cert.append(p)
    if len(cert)==128:
        break
assert len(cert)==128
# Choose residue 1 except at 2, where the base must be even.
# Correct the 2-component without changing any odd residue.
a+=D//2
assert gcd(a**3+3,W)==1
for j,p in enumerate(cert):
    v=(W*j+a)**3+3
    assert v>p and v%p==0 and gcd(v,W)==1
print("346 cubic prefix, final forced divisor, digits of shift",len(cert),cert[-1],len(str(a)))
