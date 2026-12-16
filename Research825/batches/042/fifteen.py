"""Truncated exterior graph algebras over F_2. Python 3.10+."""
from itertools import combinations
from collections import Counter

V = range(5)
pairs = list(combinations(V,2))
vectors = range(1,32)
bit = lambda x,i: (x>>i)&1
def profile(graph):
    edges = [ij for k,ij in enumerate(pairs) if bit(graph,k)]
    E = {ij:1<<k for k,ij in enumerate(edges)}
    def pair(x,y):
        return sum(E[i,j] for i,j in edges
                   if bit(x,i)*bit(y,j) ^ bit(x,j)*bit(y,i))
    mult = [[pair(x,y) for y in vectors] for x in vectors]
    norms = {sum(1<<j for j,z in enumerate(row) if not z) for row in mult}
    symbols = {0}.union(*mult)
    triangles = [(i,j,k) for i,j,k in combinations(V,3)
                 if (i,j) in E and (j,k) in E and (i,k) in E]
    # The five coefficients of multiplication by A are degree-three masks.
    for A in range(1<<len(edges)):
        col = [0]*5
        for t,(i,j,k) in enumerate(triangles):
            for a,b,c in [(i,j,k),(j,i,k),(k,i,j)]:
                if A & E[b,c]:
                    col[a] ^= 1<<t
        vals = [0]
        for c in col:
            vals += [v^c for v in vals]
        null = sum(1<<(x-1) for x in vectors if vals[x]==0)
        passes = all(N & ~null for N in norms)
        assert not passes or A not in symbols
        yield A in symbols, passes, null.bit_count()+1

stats = Counter(s for g in range(1024) for s in profile(g))
assert sum(stats.values()) == 3**10
print(sorted(stats.items()))
assert sum(n for (_,ok,_),n in stats.items() if ok) == 8848
assert sum(n for (sym,ok,_),n in stats.items() if not sym and not ok) == 11810

# Fix the plane {0,1,2,3}. DP over cosets counts supports by size, xor and
# the first coset's occupancy. No symmetry reduction inside any coset.
dp = Counter({(0,0,0):1})
for start in range(0,32,4):
    nxt = Counter()
    for r in range(3):
        for S in combinations(range(start,start+4),r):
            x = 0
            for s in S:
                x ^= s
            for (size,total,first),n in dp.items():
                nxt[size+r,total^x,first if start else r] += n
    dp = nxt
assert sum(v for (s,x,r),v in dp.items() if s==15) == 8*4*6**7
assert dp[15,0,1]==6**7 and dp[15,0,2]==0 and dp[15,0,0]==0
print("Normalized supports",dp[15,0,1])
