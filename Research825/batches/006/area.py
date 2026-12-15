"""Green 24. Exact area optimization on finite probability grids."""
from itertools import product

def g4(a,b,c):
    x,y,z=sorted((a,2*b,3*c))
    direct=4*x*y-max(0,x+y-z)**2
    D=max(0,a+2*b-3*c)
    E=max(0,abs(a-2*b)-3*c)
    assert direct==8*a*b-D*D+E*E
    if 2*max(a,b,c)<=5*min(a,b,c):
        assert D>=3*E and 9*(D*D-E*E)>=8*D*D
    return direct

def test(w):
    q=len(w)
    return sum(g4(w[(3*z-2*y)%q],w[y],w[z]) for y,z in product(range(q),repeat=2))

for q in (2,3,4,6,9,12):
    values=range(5) if q<9 else range(2,5) if q==9 else (2,5)
    n=balanced=eq=0
    for w in product(values,repeat=q):
        if not sum(w): continue
        n+=1
        score=test(w)
        bound=8*sum(w)**2
        if 2*max(w)<=5*min(w):
            balanced+=1
            assert score<=bound
        if score==bound: eq+=1
        assert score<=bound, (w,score,bound)
    print('q, profiles, balanced, ties',q,n,balanced,eq)
assert g4(0,1,0)==0
