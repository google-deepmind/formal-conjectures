"""ID 203. Exact comparisons with the stronger balanced-product trace."""
from fractions import Fraction as Q
from itertools import product
from math import comb, prod

def test(a, b, m):
    # n=m. B has diagonal b, off-diagonal +1 except edge 0--2.
    I = range(4)
    B = [[b if i == j else -1 if {i,j} == {0,2} else 1 for j in I] for i in I]
    assert b > 3
    A = [[a[i] if i == j else 0 for j in I] for i in I]
    def mul(X,Y):
        return [[sum(X[i][k]*Y[k][j] for k in I) for j in I] for i in I]
    def trace(X):
        return sum(X[i][i] for i in I)
    Z = [[0]*4 for _ in I]
    Id = [[int(i == j) for j in I] for i in I]
    T = {(0,0): Id}
    for i,j in product(range(m+1),repeat=2):
        if i+j:
            U,V = mul(A,T.get((i-1,j),Z)), mul(B,T.get((i,j-1),Z))
            T[i,j] = [[x+y for x,y in zip(u,v)] for u,v in zip(U,V)]
    avg = Q(trace(T[m,m]), comb(2*m,m))
    X = Id
    for _ in range(m):
        X = mul(mul(X,A),B)
    balanced = trace(X)
    groups = {}
    negative = 0
    for path in product(I,repeat=m):
        w = prod(B[path[j-1]][path[j]] for j in range(m))
        negative += int(w < 0)
        s = tuple(sorted(a[i] for i in path))
        groups[s] = groups.get(s,0)+w
    def h(s):
        v = [1]+[0]*m
        for x in s:
            for i in range(1,m+1):
                v[i] += x*v[i-1]
        return v[m]
    assert avg == Q(sum(w*h(s) for s,w in groups.items()),comb(2*m-1,m))
    assert balanced == sum(w*prod(s) for s,w in groups.items())
    if len(set(a)) == 2:
        assert min(groups.values()) >= 0
    else:
        assert min(groups.values()) < 0
        assert Q(max(a)**m-min(a)**m,max(a)**m+min(a)**m) < Q(b-3,b+3)**(m-2)
    assert avg > balanced
    print(a,b,m,"negative paths",negative,"negative groups",
          sum(v<0 for v in groups.values()),"gap",avg-balanced)

test([1,1,3,3],4,7)
test([1,2,3,4],10000,5)
