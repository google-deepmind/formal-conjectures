"""ID 321. Exact large-index screens and product bounds. Python 3.8+."""
from math import isqrt, prod

X = 500000
R = isqrt(X)
Y = 13
M = X // R
spf = [0]*(2*X+1)
for d in range(2,2*X+1):
    if spf[d]==0:
        for i in range(d,2*X+1,d):
            if not spf[i]:
                spf[i]=d

def support(n):
    s=set()
    while n>1:
        s.add(spf[n])
        n//=spf[n]
    return s

primes=[(p,support(p-1)) for p in range(X+1,2*X+1) if spf[p]==p]
print('321 X R Y M primes', X,R,Y,M,len(primes))
for a in [2,-4,-27,64,5**3]:
    hits=middle=large=0
    hard=None
    P=1
    for m in range(1,M+1):
        ps=[q for q in support(m) if 2<q<=Y]
        num=den=1
        for mask in range(1<<len(ps)):
            ds=[q for i,q in enumerate(ps) if (mask>>i)&1]
            val=abs(pow(a,m//prod(ds))+1)
            if len(ds)%2:
                den*=val
            else:
                num*=val
        assert num%den==0
        P*=num//den
    D=1
    for p,s in primes:
        bad=[r for r in sorted(s) if pow(a,(p-1)//r,p)==1]
        if not bad:
            hits+=1
        elif bad[0]>Y:
            if bad[-1]>R:
                large+=1
                D*=p
                if not hard:
                    hard=(p,bad[-1],(p-1)//(2*bad[-1]))
            else:
                middle+=1
    assert P%D==0
    if a==64:
        assert (hits,middle,large)==(0,0,0)
        print('321 excluded',a,hits)
        continue
    B=(P.bit_length()-1)//(X.bit_length()-1)
    assert large<=B
    print('321 base hits middle large bound first',a,hits,middle,large,B,hard)
