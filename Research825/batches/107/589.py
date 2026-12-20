"""Rank of multiplication by y^b on k[y]/y^c via distinct nonzero unit columns."""
from itertools import product
tested=0
for a,b,c in product(range(1,13),repeat=3):
    rank=len({i+b for i in range(c) if i+b<c})
    ker=sum(i+b>=c for i in range(c))
    assert ker==c-rank==min(b,c)
    base=sum(1 for i,j in product(range(a),range(b)) if i<a and j<b)
    for t in (0,1,7,10**6):
        h0=base+t*(c-rank)
        h1=t*ker
        assert h0-h1==a*b>0
        tested+=1
print(589,tested,'module cases')
