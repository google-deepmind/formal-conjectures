"""Explicit mixed-degree certificate for eight variables, all characteristics."""
from itertools import combinations
from fractions import Fraction
V=range(8)
B=[["012","045","135","167","456","457"],
   ["026","057","135","234","235","356"],
   ["046","124","137","236","245","367"],
   ["013","027","126","234","246","347"]]
B=[set(frozenset(map(int,t)) for t in C) for C in B]
pairs=list(map(frozenset,combinations(V,2)))
assert all(len(C)==6 and C-set().union(*(U for U in B if U is not C)) for C in B)
for i in V:
    assert any(i in t and sum(t-{i}<=f for f in B[0])==1 for t in B[0])
def determinant(A):
    a=[[Fraction(v) for v in row] for row in A]
    det=1
    for i in range(len(a)):
        j=next(j for j in range(i,len(a)) if a[j][i])
        if i!=j:
            a[i],a[j]=a[j],a[i]
            det=-det
        det*=a[i][i]
        for j in range(i+1,len(a)):
            t=a[j][i]/a[i][i]
            a[j]=[x-t*y for x,y in zip(a[j],a[i])]
    return det
mat=[[int(i not in p and (p|{i}) in C) for C in B for i in V] for p in pairs]
inj=[row[:24] for j,row in enumerate(mat) if j not in {2,8,17,26}]
surj=[[x for j,x in enumerate(row) if j not in {6,10,14,29}] for row in mat]
assert determinant(inj)==1 and determinant(surj)==-1
print("434 n=8: 24-row and 28-column minors",determinant(inj),determinant(surj))
