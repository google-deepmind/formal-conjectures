"""Exact diagonal, reflection, and Fourier budgets for synthetic tests."""
from fractions import Fraction as F
from collections import Counter
from itertools import combinations_with_replacement
cases=0
for Z in combinations_with_replacement(range(7),6):
    D=Counter(i-j for i in Z for j in Z)
    assert D[0]==sum(r*r for r in Counter(Z).values())>=len(Z)
    assert all(D[x]==D[-x] for x in range(7))
    for a in range(7):
        for b in range(7):
            assert sum(D[x] for x in range(-a,b+1))==D[0]+sum(D[x]+D[-x] for x in range(1,min(a,b)+1))+sum(D[x] for x in range(min(a,b)+1,max(a,b)+1))
    cases+=1
print("522 interval and multiplicity cases",cases)
for d in range(2,202):
    a=F(1,d)
    # Inner product of the two triangular Fourier transforms.
    integral=2/a*(a-(1+1/a)*a**2/2+a**3/(3*a))
    assert integral==1-a/3
    assert 1+1/a-integral==1/a+a/3
print("522 Fourier budgets",d-1)
for d in range(2,52):
    for n in range(d+1,3*d+1):
        atom=F(1,n)
        assert not F(1,d)<=atom<=1 and 0<atom<=1
print("522 moving-gap checks",sum(2*d for d in range(2,52)))
