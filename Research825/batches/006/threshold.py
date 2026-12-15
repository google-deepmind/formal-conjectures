"""Small exact thresholds for Green 25 by a triangle budget and matching witnesses."""
from itertools import combinations
from math import comb
from functools import lru_cache

def witness(n):
    if n<=10: return [(i,) for i in range(1,n+1)]
    parts=[(i,n+1-i) for i in range(1,n//2+1)]
    if n%2:
        m=(n+1)//2
        if n>30:
            parts.pop()
            parts.append((m-1,m,m+1))
        else:
            parts.append((m,))
    return parts

def test(n):
    P=witness(n)
    S={x+y for B in P for x,y in combinations(B,2)}
    assert sorted(x for B in P for x in B)==list(range(1,n+1))
    s=(n-1)//10
    assert len(S)<=s
    lower=n if s==0 else (n-comb(s,3)+1)//2
    assert len(P)==lower
    return lower

# Independent subset recurrence for the exact threshold for N up to 15.
def first(n):
    def cover(S):
        # smallest vertex v must be in a clique among v and its neighbours
        @lru_cache(None)
        def dp(rem):
            if not rem: return 0
            v=rem[0]
            nbr=[u for u in rem[1:] if u+v in S]
            return 1+min(dp(tuple(x for x in rem[1:] if x not in T))
                         for r in range(len(nbr)+1) for T in combinations(nbr,r)
                         if all(x+y in S for x,y in combinations(T,2)))
        return dp(tuple(range(1,n+1)))
    return min(cover(S) for S in combinations(range(3,2*n),(n-1)//10))

for n in range(1,41):
    k=test(n)
    if n<=15: assert k==first(n)
print('First failing k, N=1..40:',*(test(n) for n in range(1,41)))
