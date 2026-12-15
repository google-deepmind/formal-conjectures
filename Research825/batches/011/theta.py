"""ID 057. Exact occupancy and two-sided lifting checks."""
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from math import comb

def covers(n,a,t):
    return len({(x+y)%n for x in a for y in t})==n

@lru_cache(None)
def witness(n,a,c):
    # A shift of a nonempty cover contains zero. Pad to c distinct shifts.
    for extra in combinations(range(1,n),min(c,n)-1):
        if covers(n,a,(0,*extra)):
            return (0,*extra)
    return None

def probability(n,k,c):
    return Fraction(sum(witness(n,a,c) is not None
                        for a in combinations(range(n),k)),comb(n,k))

def check(p,q,k,c):
    m,r=divmod(p,q)
    L=m+(p-1+q-1)//q
    hist=[0]*(q+1)
    actual=0
    checks=0
    for a in combinations(range(p),k):
        b=tuple(sorted({x%q for x in a if x<m*q}))
        hist[len(b)]+=1
        t=witness(q,b,c)
        if t:
            actual+=1
            lifted={d%p for d in range(1-m*q,p) if d%q in t}
            assert len(lifted)<=L*c and covers(p,a,lifted)
            checks+=1
    total=comb(p,k)
    good=Fraction(0)
    for j in range(q+1):
        weight=comb(q,j)*sum((-1)**(j-i)*comb(j,i)*comb(r+m*i,k)
                              for i in range(j+1))
        assert weight==hist[j]
        good+=Fraction(weight,total)*probability(q,j,c)
    assert good==Fraction(actual,total)
    bound=probability(p,k,L*c)
    assert good<=bound
    losses=sum((k-j)*u for j,u in enumerate(hist))
    assert Fraction(losses,total)<=Fraction(k*r,p)+Fraction(comb(k,2),q)
    print("057 p q k c",p,q,k,c,"lifted",checks,
          "success",good,"full budget",bound)

if __name__=="__main__":
    assert __debug__
    for row in [(7,3,2,2),(11,5,3,2),(13,5,4,2),(17,7,4,2),
                (17,7,3,3),(19,7,4,2),(19,7,5,2)]:
        check(*row)
    assert covers(3,(0,1),(1,2))
    t=tuple(y for y in range(7) if y%3 in (1,2))
    assert not covers(7,(0,1),t)
    print("057 one-sided lift misses 0 at p=7")
