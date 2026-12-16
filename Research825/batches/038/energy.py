"""ID 239. Local spectral alternatives, using integer and rational arithmetic."""
from itertools import product, permutations
from fractions import Fraction as Q
from collections import Counter

counts=Counter()
for p in range(1,5):
    for q in range(p,5):
        for bits in product(range(2),repeat=p*q):
            rows=[sum(bits[i*q:i*q+q]) for i in range(p)]
            cols=[sum(bits[j::q]) for j in range(q)]
            if len(set(rows))>1 or len(set(cols))>1:
                deg,n,m=(rows,p,q) if len(set(rows))>1 else (cols,q,p)
                b2=Q(n*sum(x*x for x in deg)-sum(deg)**2,n*m)
                assert b2>=Q(1,2*m)
                counts['unequal']+=1
                continue
            r=rows[0]
            if r in (0,q):
                counts['constant']+=1
            elif min(r,q-r)==1:
                assert p==q
                counts['matching type']+=1
            else:
                assert Q(p*r*(q-r),q*(p-1))>=Q(6,5)
                counts['spectral']+=1
print('239 binary blocks through 4 by 4',sorted(counts.items()))
# Normalize two consecutive edges to -I. Test every possible closing edge on the zero-sum subspace.
for p in range(2,7):
    n=0
    for s,perm in [(0,tuple(range(p)))]+list(product((-1,1),permutations(range(p)))):
        def col(i):
            return tuple(s*(int(perm[i]==j)-int(perm[0]==j)) + int(i==j)-int(j==0) for j in range(p))
        errors=[sum(t*t for t in col(i)) for i in range(1,p)]
        if any(errors):
            assert max(errors)>=2
            n+=1
    assert n==1+2*len(list(permutations(range(p))))-(2 if p==2 else 1)
    print('239 size, inconsistent labeled closures',p,n)
