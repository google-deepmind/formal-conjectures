"""ID 527. Integer checks of the escape order and Veronese factorization."""
from math import comb, factorial, prod, gcd

def fall(x,k):
    return prod(range(x-k+1,x+1))

def test(a,b,d):
    assert gcd(a,b)==1
    # Residue minima for S = <a,b> since jb have distinct residues.
    minima={j*b%a:j*b for j in range(a)}
    def ok(t):return t>=minima[t%a]
    counts=[0,0]
    for s in range(1,11):
        if not ok(s):continue
        A=[next(i for i in range(r,(a-1)*b+s+1,s) if ok(i)) for r in range(s)]
        assert len(set(A))==s and 0 in A
        assert all(not ok(t-s) for t in A)
        z=sum(t>s for t in A)
        if s==a:assert z==s-1
        k=d*s+z
        for u in range(d*s+1):
            v=d*s-u
            def P(x,y):
                return fall(x,u)*fall(y,v)*prod(x+y-d*t for t in A if t>s)
            assert P(u,v)!=0
            for t in range(0,(a-1)*b+s+3):
                if not ok(t):continue
                for x in range(d*t+1):
                    y=d*t-x
                    if x<u or y<v or not ok(t-s):
                        assert P(x,y)==0
                    counts[1]+=1
            # Along the diagonal in exponent space the leading coefficient is 2^z.
            vals=[P(d*a*j,d*a*j) for j in range(k+2)]
            for _ in range(k): vals=[y-x for x,y in zip(vals,vals[1:])]
            assert vals==[factorial(k)*2**z*(d*a)**k]*2
            counts[0]+=1
    return counts

r=[test(a,b,d) for a,b in [(1,1),(2,3),(3,5),(4,7),(5,8)] for d in range(1,5)]
print('527 escape operators and input monomials',sum(x for x,y in r),sum(y for x,y in r))
n=0
for d in range(2,9):
    for k in range(d):
        for u in range(k+1):
            v=k-u
            for i in range(k+1):
                j=k-i
                # (x1 partial_2) composed with x1^i x2^j partial_1^u partial_2^v
                for x in range(u,u+k+3):
                    for y in range(v,v+k+3):
                        h=fall(x,u)*fall(y,v)
                        assert h*(y-v+j)==fall(x,u)*fall(y,v+1)+j*h
                        n+=1
print('527 order-raising composition checks',n)
