"""ID 097. Exact determinant, cyclic labels and convex optimization."""
from itertools import combinations
from math import gcd

def det(p,q,r):
    a,b=p
    c,d=q
    e,f=r
    return (c-a)*(f-b)-(e-a)*(d-b)

def point(t):
    return t*t+1,t*(t*t+1)

def partitions(n,cap):
    if n==0:
        yield ()
    for k in range(min(n,cap),0,-1):
        for rem in partitions(n-k,k):
            yield (k,)+rem

def test():
    checked=0
    for a,b,c in combinations(range(-15,16),3):
        v=det(point(a),point(b),point(c))
        assert v==(b-a)*(c-a)*(c-b)*(a*b+b*c+c*a-1)
        checked+=1
    print('097 exact determinant identities',checked)
    for m in range(2,122):
        # Distinct cyclic parameters with sum zero, omitting repeated labels.
        triples=sum((i+j+k)%m==0 for i,j,k in combinations(range(m),3))
        assert 6*triples==m*m-3*m+2*gcd(3,m)
    print('097 cyclic sizes tested',120)
    count=0
    for n in range(1,41):
        opt=[-1]*(n+1)
        for parts in partitions(n,n):
            val=sum(m*m for m in parts)
            opt[parts[0]]=max(opt[parts[0]],val)
            count+=1
        for b in range(1,n+1):
            t,r=divmod(n,b)
            assert max(opt[:b+1])==t*b*b+r*r
    print('097 integer partitions checked',count)
    for sizes in [(101,101,49),(1001,1001,499),(10001,10001,4999)]:
        assert all(m%3 for m in sizes)
        n=sum(sizes)
        pairs=sum(m*m-3*m+2 for m in sizes)
        print('097 block sizes, ordered rich pairs, n squared',sizes,pairs,n*n)

if __name__=='__main__':
    test()
