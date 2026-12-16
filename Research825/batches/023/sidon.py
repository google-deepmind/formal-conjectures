"""ID 121. Exact weighted peeling, including negative inputs and binary carries."""
from itertools import combinations
from fractions import Fraction


def support(x):
    out = []
    i = 0
    while x:
        if x % 2:
            x -= 2 - x % 4
            out.append(i)
        x //= 2
        i += 1
    return out


def weight(x,j):
    q = 2**(j+1)
    return Fraction(min(x%q, (-x)%q), q//2)


def color(A):
    digits = {x:support(x) for x in A}
    remaining = set(A)
    stack = []
    K = 1
    while remaining:
        J = set().union(*(digits[x] for x in remaining))
        total,j = min((sum(weight(x,i) for x in remaining),i) for i in J)
        assert total*len(J) <= 2*sum(len(digits[x]) for x in remaining)
        x = min(x for x in remaining if j in digits[x])
        assert weight(x,j)>=Fraction(1,2)
        K = max(K,int(2*total)+1)
        remaining.remove(x)
        stack.append((x,j))
    pools = []
    for x,j in reversed(stack):
        for P in pools:
            if sum(weight(y,j) for y in P) < weight(x,j):
                P.append(x)
                break
        else:
            pools.append([x])
    assert len(pools)<=K
    assert sorted(x for P in pools for x in P)==sorted(A)
    for P in pools:
        sums = {0}
        for x in P:
            shifted = {s+x for s in sums}
            assert sums.isdisjoint(shifted)
            sums |= shifted
    return len(pools)


if __name__=="__main__":
    a = [i for i in range(-5,6) if i]
    sizes = [color(A) for k in range(1,len(a)+1) for A in combinations(a,k)]
    print("121 families, largest greedy color count",len(sizes),max(sizes))
    for k in [4,8,12,16]:
        A = [x for i in range(1,k+1) for x in (4**i,4**i+1,1-4**i)]
        print("121 sparse input size, colors",len(A),color(A))
    assert len({0,1,3,4,1^3,1^4,3^4,1^3^4})==8 and 1+3==4
