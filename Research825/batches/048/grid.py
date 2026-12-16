"""ID 293. Integer coordinates make all grid shift averages exact."""
from itertools import product, combinations
from collections import Counter
from fractions import Fraction as F


def mst(points):
    # Kruskal, using endpoint labels as component names.
    label = {x:x for x in points}
    edges = []
    for d, x, y in sorted((max(abs(a-b) for a,b in zip(x,y)),x,y)
                          for x,y in combinations(points,2)):
        if label[x] != label[y]:
            edges.append((d,x,y))
            left, right = label[x], label[y]
            label = {v:left if k==right else k for v,k in label.items()}
    assert len(edges) == max(len(points)-1,0)
    return edges


def test(model,h,edges):
    n, nd = sum(model.values()), len(model)
    lost = parity = 0
    for a,b in product(range(h),repeat=2):
        counts = Counter()
        for (x,y),m in model.items():
            counts[(x+a)//h,(y+b)//h] += m
        lost += n-len(counts)
        parity += n-sum(k%2 for k in counts.values())
    D, P = F(lost,h*h), F(parity,h*h)
    low = sum(F(max(0,h-abs(x[0]-y[0]))*max(0,h-abs(x[1]-y[1])),h*h)
              for d,x,y in edges)
    high = sum(d<h for d,x,y in edges)
    assert low <= D-(n-nd) <= high
    assert D <= P <= 2*D
    if h==1:
        assert D==n-nd
    return D,P


lattice = list(product(range(3),range(2)))
tested = 0
for weights in product(range(3),repeat=len(lattice)):
    model = {p:m for p,m in zip(lattice,weights) if m}
    edges = mst(model)
    for h in range(1,6):
        test(model,h,edges)
        tested += 1
print('293 exact grid models x scales',tested)
points = {(i,0):1 for i in range(20)}
print('293 simple cluster h=100 deficit, parity', *test(points,100,mst(points)))
