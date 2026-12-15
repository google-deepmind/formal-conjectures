"""Green 32. Exact finite checks. Run with Python 3.10+ without -O."""
from fractions import Fraction as Q
from math import isqrt, factorial

def prime_by_trial(p):
    assert p >= 2 and all(p%d for d in range(2,isqrt(p)+1))

def maxgap(A,p,c):
    B=sorted(x*c%p for x in A)
    return max(y-x-1 for x,y in zip(B,B[1:]+[p+B[0]]))

def alteration():
    for n,bound,lam in [(100,10**8,Q(96)),(10000,2**137,Q(9897,100))]:
        assert (Q(99,100)*n-1)/(n+1)*(100-Q(1,n)) >= lam
        assert sum(lam**j/factorial(j) for j in range(201)) > 1+50*bound
    k=2**68-263
    p=k*2**69+1
    assert 0<k<2**69 and k%2 and pow(3,(p-1)//2,p)==p-1
    print("Green32 Proth prime",p,"size",isqrt(p),"length",isqrt(10000*p))

def counterexample():
    p=65537
    prime_by_trial(p)
    A={x**3%p for x in range(isqrt(p))}
    assert len(A)==isqrt(p)
    g,c=max((maxgap(A,p,c),c) for c in range(1,(p+1)//2))
    assert g<isqrt(10000*p)
    print("Green32 cubes",p,"max gap",g,"at multiplier",c,"required",isqrt(10000*p))

def forest():
    p=4000037
    prime_by_trial(p)
    d=334777
    e=d*1414%p
    A=set()
    for j in range(5):
        row=[(d*(800000*j+min(i,199))+e*max(i-199,0))%p for i in range(400)]
        assert all((y-x)%p==(d if i<199 else e) for i,(x,y) in enumerate(zip(row,row[1:])))
        A.update(row)
    assert len(A)==isqrt(p)
    # Normalize cd = x up to reflection. For x above this bound the first term
    # already exceeds the cost at x=1.
    first=995+1000*1414
    cost,x=min((995*i+1000*min(1414*i%p,-1414*i%p),i)
               for i in range(1,first//995+1))
    c=x*pow(d,-1,p)%p
    L=isqrt(10000*p)
    assert cost+5*L<p and maxgap(A,p,c)>=L
    print("Green32 forest",p,"cost",cost,"multiplier",c,"gap",maxgap(A,p,c),"required",L)

if __name__=="__main__":
    assert __debug__
    alteration()
    counterexample()
    forest()
