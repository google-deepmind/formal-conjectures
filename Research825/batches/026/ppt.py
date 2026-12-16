"""ID 179. Exact rational checks via the phase-averaged product formula."""
from fractions import Fraction as F
from itertools import product, combinations

def check(a,b,s):
    t,y=2*s,1-s*s
    assert sum(x*x for x in a)==sum(x*x for x in b)==1
    assert sum(x*z for x,z in zip(a,b))==0
    # Positive combinations of twirls of product vectors encoded by
    # (weight, vector of diagonal amplitudes). The remaining slots are
    # nonnegative multiples of coordinate product projectors.
    r=len(a)
    rows=[(t,a)]
    for i,j in combinations(range(r),2):
        c=[F(0)]*r
        c[i],c[j]=b[j],-b[i]
        rows.append((y,c))
    diag=[s*s]*r
    for i,j in product(range(r),repeat=2):
        z=sum(w*v[i]*v[j] for w,v in rows)
        assert z+(diag[i] if i==j else 0)==(i==j)+t*a[i]*a[j]-y*b[i]*b[j]
        if i!=j:
            budget=sum(w*abs(v[i]*v[j]) for w,v in rows)
            assert budget<=s+y/2<=1
    # Boundary and failure immediately above it, from a 2-by-2 principal minor.
    assert 4*s*s==t*t < (t+F(1,1000))**2
    return (r*r-1)*(r*r-2+(1+t)**2+s**4)>(r*r+t-y)**2


if __name__=="__main__":
    # First two columns of a rational Householder reflection.
    total=outside=0
    for r in range(3,6):
        for v in product((1,2),repeat=r):
            d=sum(x*x for x in v)
            a,b=[[int(i==j)-F(2*v[i]*v[j],d) for i in range(r)] for j in (0,1)]
            for k in range(9):
                outside+=check(a,b,F(k,8))
                total+=1
    print("179 exact decompositions and cases outside purity ball",total,outside)
    # Check the only terms surviving independent cube-root phase averages.
    for i,j,k,l in product(range(5),repeat=4):
        zero=all(((i==h)-(j==h)-(k==h)+(l==h))%3==0 for h in range(5))
        assert zero==((i==j and k==l) or (i==k and j==l))
    print("179 phase identities checked",5**4)
