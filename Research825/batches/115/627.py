"""Finite topology boundary and a separate trace-filter incidence check."""
from itertools import combinations, product

def topologies(n):
    # Preorders via minimal open neighbourhoods. Transitivity makes
    # each neighbourhood open and is sufficient on a finite ground set.
    rows=[[m for m in range(1<<n) if (m>>i)&1] for i in range(n)]
    for U in product(*rows):
        if all(not (a>>j&1) or not (b & ~a)
               for a in U for j,b in enumerate(U)):
            yield U

for n,expected in enumerate([1,1,4,29,355]):
    total=t2=0
    for U in topologies(n):
        total+=1
        hausdorff=all(not (a&b) for a,b in combinations(U,2))
        assert hausdorff==all(a==1<<i for i,a in enumerate(U))
        t2+=int(hausdorff)
    assert total==expected and t2==1
    print(627,n,total,t2)

# Three neighbours on a six-point carrier, each with a two-point
# footprint B_i disjoint from V_i. Enumerate the most permissive
# V_i = complement of B_i. Minimize number of witnesses needed.
footprints=[m for m in range(64) if m.bit_count()==2]
hist=[0]*4
for B in combinations(footprints,3):
    V=[63^b for b in B]
    candidates=[A for A in range(64) if sum((A&b)==b for b in B)>=2]
    choices=[W for n in range(4) for W in combinations(V,n)]
    k=next(len(W) for W in choices if
           all(any((A&~v).bit_count()>=2 for v in W) for A in candidates))
    assert k<=2
    hist[k]+=1
print(627,'minimum separating subfamily histogram',hist)
