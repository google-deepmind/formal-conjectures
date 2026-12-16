"""ID 107. Exact arithmetic and exhaustive small-grid sanity checks."""
from itertools import combinations, product

def check(points):
    best = len(points)
    covered = set()
    for (a,b),(c,d) in combinations(points,2):
        vals = [(c-a)*(y-b)-(d-b)*(x-a) for x,y in points]
        imbalance = abs(sum((v>0)-(v<0) for v in vals))
        best = min(best, imbalance)
        line = [p for p,v in zip(points,vals) if v == 0]
        for i,p in enumerate(line,1):  # lexicographic order along each line
            if abs(len(line)+1-2*i) >= imbalance + (len(points)%2==0):
                covered.add(p)
    assert len(covered) == len(points)
    return best


grid = list(product(range(3),range(4)))
scores = [check(p) for k in range(2,13) for p in combinations(grid,k)]
print(len(scores),max(scores))
