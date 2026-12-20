"""New Mersenne conjecture through 2047 by exact integer certificates."""
from math import isqrt,prod
from collections import Counter

def prime(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))

# Prime product certificates for 2^(p-1)-1
F={3:[3],5:[3,5],7:[3,3,7],13:[3,3,5,7,13],17:[3,5,17,257],
   19:[3,3,3,7,19,73],31:[3,3,7,11,31,151,331],
   61:[3,3,5,5,7,11,13,31,41,61,151,331,1321],
   127:[3,3,3,7,7,19,43,73,127,337,77158673929,649657,92737,5419]}
assert all(prime(r) for r in {q for row in F.values() for q in row}|{2})

def lucas(n,factors):
    assert prod(factors)==n-1
    a=next(a for a in range(2,min(n,1000)) if pow(a,n-1,n)==1
           and all(pow(a,(n-1)//q,n)!=1 for q in set(factors)))
    return a

def negative(n):
    return any(pow(a,n-1,n)!=1 for a in range(3,min(n,12)))

def form(p):
    return any(p in (2**k+1,2**k-1,4**k+3,max(0,4**k-3))
               for k in range((p+3).bit_length()))

covered=Counter()
roots=[]
for p in range(1,2048,2):
    m=(1<<p)-1
    w=(m+2)//3
    assert 3*w==m+2
    if p==1:
        assert m==w==1
        covered['unit']+=1
    elif not prime(p):
        d=next(i for i in range(2,p) if p%i==0)
        a=(1<<d)-1
        b=((1<<d)+1)//3
        assert 1<a<m and 1<b<w and m%a==w%b==0
        covered['nonprime']+=1
    elif p in F:
        assert form(p)
        factors=[2]+F[p]
        u=lucas(m,factors)
        factors.remove(3)
        roots.append((p,u,lucas(w,factors)))
        covered['all']+=1
    elif form(p):
        assert negative(m) and negative(w)
        covered['special only']+=1
    elif negative(m):covered['M ruled out']+=1
    else:
        assert negative(w)
        covered['W ruled out']+=1
print('513',dict(covered))
print('513 Lucas witnesses',roots)
