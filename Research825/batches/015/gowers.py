"""Local IDs 080 and 081. Exact finite tests of the digit graph obstruction."""
from collections import Counter
from itertools import product
from math import isqrt
from fractions import Fraction


def digits(p):
    L = isqrt(p)
    w = (L+1)//2
    g = {L*u+v: u for u,v in product(range(w), repeat=2)}
    assert len(g)==w*w and 9*len(g)>=p
    sums = {}
    for x,y in product(g,repeat=2):
        assert x+y<p
        assert sums.setdefault(x+y,g[x]+g[y])==g[x]+g[y]
    return w,g


def cube_test(p,s):
    # Enumerate x-cubes using x and neighbours, then use multilinearity
    # to check all y and auxiliary cubes on each supported x-cube.
    w,g = digits(p)
    k = s+1
    corners = list(product(range(2),repeat=k))
    count=0
    for x,*others in product(g,repeat=k+1):
        steps = [v-x for v in others]
        verts = [(x+sum(a*b for a,b in zip(e,steps)))%p for e in corners]
        if not all(v in g for v in verts):
            continue
        count+=1
        for e,v in zip(corners,verts):
            assert (g[v]-g[x]-sum(a*(g[b]-g[x]) for a,b in zip(e,others)))%p==0
        # The additional s-1 factors are arbitrary affine functions
        # of the corner bits. Test each product of basis monomials.
        for factors in product(range(k+1),repeat=s-1):
            t=sum((-1)**sum(e)*g[v] for e,v in zip(corners,verts)
                  if all((e+(1,))[j] for j in factors))
            assert t%p==0
    powered=Fraction(count,p**(k+1))
    assert powered>=Fraction(w*w,p)**(2**k)
    print("080/081 s, p, |S|, U^(2^k)",s,p,len(g),powered)


def coupled_test(p):
    # Two x and two y coordinates, every matrix A and every symmetric B.
    # Bucket [u-Ax] modulo im(B), taking the maximum over every offset b.
    w,g=digits(p)
    inputs=list(product(g,repeat=2))
    directions=Counter()
    for a,b,c in product(range(p),repeat=3):
        if (a*c-b*b)%p:
            key=(2,)
        elif a==b==c==0:
            key=(0,)
        else:
            u,v=(a,b) if a or b else (b,c)
            key=(1,1,v*pow(u,-1,p)%p) if u else (1,0,1)
        directions[key]+=1
    assert sum(directions.values())==p**3
    maxima=[0]*3
    for a,b,c,d in product(range(p),repeat=4):
        pts=[((g[x]-a*x-b*y)%p,(g[y]-c*x-d*y)%p) for x,y in inputs]
        for key in directions:
            t=key[0]
            if t==2:
                peak=len(pts)
            elif t==1:
                peak=max(Counter((key[1]*v-key[2]*u)%p for u,v in pts).values())
            else:
                peak=max(Counter(pts).values())
            assert peak<=w**(2+t)
            assert peak**2<=p**t*w**4
            maxima[t]=max(maxima[t],peak)
    print("080 p, (A,B,b) covered, rank 0/1/2 maxima",p,p**9,maxima)


def derivative_test(p):
    # s=3: test every monomial of degree <=3 under differencing in z,
    # then count the surviving digit coordinate for two blocks.
    w,g=digits(p)
    for a,b,c in product(range(4),repeat=3):
        if a+b+c>3:
            continue
        for z,h in product(range(p),repeat=2):
            assert ((z+h)**c-z**c)%p==0 or a+b<=2
    for x in g:
        for y,z,h in product(range(p),repeat=3):
            assert (g[x]*y*z-g[x]*y*((z+h)%p)+g[x]*y*h)%p==0
    total=sum(Fraction(w,p)**sum(t!=0 for t in h)
              for h in product(range(p),repeat=2))/p**2
    assert total==(Fraction(1,p)+Fraction(p-1,p)*Fraction(w,p))**2
    print("081 p, two-coordinate differenced upper bound",p,total)


if __name__=="__main__":
    assert __debug__
    for p in (5,11,29):
        cube_test(p,2)
    for p in (5,11):
        coupled_test(p)
        cube_test(p,3)
        derivative_test(p)
