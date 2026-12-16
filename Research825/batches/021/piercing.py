"""ID 111. Exact weak two-point nets and the four-extremes test."""
from itertools import combinations, product
from functools import lru_cache

def hull(points):
    x,y=zip(*points)
    return min(x),max(x),min(y),max(y)

def contains(rect,z):
    a,b,c,d=rect
    return a<=z[0]<=b and c<=z[1]<=d

def cost(A):
    family=[hull(pair) for pair in combinations(A,2)]
    masks={sum(1<<i for i,r in enumerate(family) if contains(r,z))
           for z in product(*map(set,zip(*A)))}
    maximal=[x for x in masks if not any(x!=y and x&y==x for y in masks)]
    @lru_cache(None)
    def hit(todo):
        if not todo:
            return 0
        return 1+min(hit(todo & ~mask) for mask in maximal if mask&(todo&-todo))
    return hit((1<<len(family))-1)

grid=list(product(range(3),repeat=2))
for pts in combinations(grid,4):
    boxes=list(map(hull,combinations(pts,2)))
    for z in grid:
        assert contains(hull(pts),z)==any(contains(r,z) for r in boxes)
print('111 four-point sets on 3x3 checked',126)
# A matching certificate gives the fractional lower bound 3 per copy.
for copies in (1,2,3):
    A=[(10*i+x,10*i+y) for i in range(copies)
       for x,y in enumerate((5,2,1,3,4,0))]
    assert cost(A[:6])==4
    packing=[hull(A[j:j+2]) for j in range(0,len(A),2)]
    assert all(b[1]<c[0] for b,c in combinations(packing,2))
    # Local obstructions are disjoint. Check end-to-end for up to three copies.
    assert cost(A)==4*copies
    print('111 copies, fractional, integral',copies,3*copies,4*copies)
