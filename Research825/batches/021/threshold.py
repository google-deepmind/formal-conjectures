"""ID 110. Weak rectangle piercing, coordinates in rank order, exact integer search."""
from itertools import combinations, permutations
from functools import lru_cache


def solve(perm, k):
    n = len(perm)
    boxes = []
    for I in combinations(range(n), k):
        a,b = I[0],I[-1]
        c,d = min(perm[i] for i in I),max(perm[i] for i in I)
        if sum(c<=perm[i]<=d for i in range(a,b+1))==k:
            boxes.append((a,b,c,d))
    masks = set()
    for x in range(n):
        for y in range(n):
            masks.add(sum(1<<j for j,(a,b,c,d) in enumerate(boxes)
                          if a<=x<=b and c<=y<=d))
    mx = []
    for m in sorted(masks,key=int.bit_count,reverse=True):
        if not any(m & h == m for h in mx):
            mx.append(m)
    opts = sorted([(1<<j,[m for m in mx if m>>j&1]) for j in range(len(boxes))],
                  key=lambda z:len(z[1]))

    @lru_cache(None)
    def feasible(left, t):
        if not left:
            return True
        if not t:
            return False
        options = next(v for b,v in opts if b&left)
        return any(feasible(left & ~m,t-1) for m in options)
    for t in range(n//k,n+1):
        if feasible((1<<len(boxes))-1,t):
            return t


if __name__ == "__main__":
    from fractions import Fraction as F
    eps, alpha, beta = F(1,100), F(4,25), F(1,60000)
    assert 1 - 4*eps == 6*alpha
    assert eps**2 == 6*beta
    assert 469*alpha > 75
    # 5/2 < e < 3, 2s > 2r / 10^10
    B = 18/beta * (3*10**10//2)**2 * F(2,5)**75
    assert B < 1
    assert 470 + 16 == F(972,2)
    print("upper bound on probability base", float(B))
    for k in (2,3):
        for n in range(2,8):
            c = sum(solve(perm,k)>n//2 for perm in permutations(range(n)))
            print("threshold, n, exceptions", k, n, c)
    assert solve((0,2,3,1,4),2)==3
