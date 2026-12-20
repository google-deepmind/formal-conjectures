"""Small full-incidence models only. No astronomical integer materialized."""
from itertools import product, permutations

for q in (2,3,5,7,11,13,17,19):
    V=[p for p in product(range(q),repeat=3) if next((x for x in p if x),0)==1]
    v=q*q+q+1
    assert len(V)==v
    lines=[{i for i,p in enumerate(V) if sum(a*b for a,b in zip(p,l))%q==0} for l in V]
    assert all(len(L)==q+1 for L in lines)
    assert all(len(L&M)==1 for i,L in enumerate(lines) for M in lines[:i])
    # A far endpoint may share its underlying point with d entries.
    d=q*q
    m=v*d
    K=v*(d-1)+v*q+m
    assert K==2*m+q**3-1
    assert v*(q+1)*d*d>q**7
    # q*d entries on underlying points other than that of the largest row.
    # Of those, at least ceil(q*d/2) lie on a common side.
    smin=(q*d+1)//2-d
    assert min(max(x,q*d-x)-d for x in range(q*d+1))==smin
    if q<=7:
        assert min(max(r.index(q),q-r.index(q))-1 for r in permutations(range(q+1)))==(q+1)//2-1
    print('580 q,v,tagged incidents,K,necessary exception budget',q,v,v*(q+1)*d*d,K,(smin+3)//4)
