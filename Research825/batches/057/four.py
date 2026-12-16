"""339. Exact face patterns, simplex obstruction and rotation slack."""
from fractions import Fraction as F
from itertools import combinations

patterns=[]
for r in range(3):
    d=4-r
    for a in range(1,d):
        for b in range(1,d+1-a):
            c2=F(a*b,(d+1-a)*(d+1-b))
            patterns.append((r,a,b,c2))
            if (r,a,b)!=(0,2,2):
                assert c2<=F(3,8)
            else:
                assert c2==F(4,9)
print('339 support patterns',patterns)
# Simplex coordinates in the sum-zero hyperplane. Each vertex has norm^2 20.
W=[tuple(5*(j==i)-1 for j in range(5)) for i in range(5)]
X={pair:tuple(x+y for x,y in zip(W[pair[0]],W[pair[1]]))
   for pair in combinations(range(5),2)}
def dot(x,y):
    return sum(a*b for a,b in zip(x,y))
edges=[]
for a,b in combinations(X,2):
    if set(a).isdisjoint(b):
        edges.append((a,b))
        x,y=X[a],X[b]
        assert dot(x,x)==dot(y,y)==30 and dot(x,y)==-20
        assert F(dot(x,x)+dot(y,y)-2*dot(x,y),100)==1
assert len(edges)==15
assert F(15,16)<1
assert (F(2,3)-F(1,10**14))**2>F(3,8)
assert 1/(F(2,3)-F(1,10**14))**2 < F(9,4)+F(1,10**12)
assert F(3,5)*F(1,2)*F(1,100) > (1+F(2,10000))**2-1
print('339 critical pairs',len(edges),'rotation union bound',F(len(edges),16))
