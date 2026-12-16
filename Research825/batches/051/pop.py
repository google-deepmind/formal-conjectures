"""ID 308. Exact split-prime test via all roots in F_p."""
from math import gcd,isqrt,comb

def prime(p):
    return p>=2 and all(p%d for d in range(2,isqrt(p)+1))

def passes(p,e,roots,c):
    return all(pow((x+c)%p,e,p)==(pow(x,e,p)+c)%p for x in roots)

def folded(p,r,e,c):
    v=[0]*r
    for j in range(e+1):
        v[j%r]+=comb(e,j)*pow(c,e-j,p)
    v[e%r]-=1
    v[0]-=c
    return all(a%p==0 for a in v)

pairs=extra=trials=direct=outside=0
examples=[]
for p in range(5,1000):
    if not prime(p):
        continue
    for r in range(3,p):
        if (p-1)%r:
            continue
        d=(p-1)//r
        roots=[i for i in range(1,p) if pow(i,r,p)==1]
        assert len(roots)==r
        distinct=pow(-2,r,p)!=1
        good=(r>=2*d or (distinct and r>d))
        extended=(2*d<=r+2 or (distinct and d<=r+1))
        pairs+=int(extended)
        if extended and 2*d>r+2:
            extra+=1
            if len(examples)<6:
                examples.append((p,r))
        for e in range(1,p-1):
            if gcd(e,r)!=1:
                continue
            trials+=1
            a=passes(p,e,roots,-1)
            b=passes(p,e,roots,2)
            if p<=67:
                assert a==folded(p,r,e,-1) and b==folded(p,r,e,2)
                direct+=1
            if r>=2*d and a:
                assert e==1
            if good and a and b:
                assert e==1
            if extended and a and b:
                assert e*e%r==1
            if not extended and a and b and e*e%r!=1:
                outside+=1
print('308 split pairs covered, extra pairs, examples',pairs,extra,examples)
print('308 exponent tests, direct cross-checks, local escapes',trials,direct,outside)
