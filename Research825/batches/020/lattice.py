"""ID 106. Check maximal minors, small indices and the alteration margin."""
from fractions import Fraction as F
from itertools import product, permutations

def forms(q):
    for x,y in product(range(-q,q+1),repeat=2):
        z=q-x-y
        if abs(z)<=q and sum(w!=0 for w in (x,y,z))>=2:
            yield (x,y,z)

def check(q):
    count=0
    for a,b in permutations(forms(q),2):
        if any(abs(a[i]*b[j]-a[j]*b[i])>q*q
               for i,j in [(0,1),(0,2),(1,2)]):
            continue
        def residues(v):
            return tuple(sum(u*w for u,w in zip(c,v))%q for c in (a,b))
        # Each coset has a representative modulo q.
        image={residues(v) for v in product(range(q),repeat=3)}
        if len(image)!=q:
            continue
        assert sum(residues(v)==(0,0) for v in product(range(q),repeat=3))==q*q
        count+=1
    return count

def margin(d):
    # Upper bound on expected bad sets divided by expected sample size.
    return 8*400*F(1,2**16)*(1+F(2,d-5))  # 2^(d-17) times 2^(4-d)

for q in range(1,6):
    n=check(q)
    print("106 index, ordered form pairs",q,n)
    assert (q==1)==(n==0)
for d in (20,100,200):
    assert margin(d)<F(1,10)
    print("106 d, upper bound at sample multiplier 2^((d-17)/4)",d,margin(d))
