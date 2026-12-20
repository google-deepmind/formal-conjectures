from functools import lru_cache
E = "0-1 0-2 0-5 1-3 1-4 2-3 2-4 3-5 4-6 5-7 6-8 7-8 8-18 9-10 9-11 9-14 10-12 10-13 11-12 11-13 12-14 13-15 14-16 15-17 16-17 17-18 18-19"
n = 20
V = (1 << n) - 1
A = [0]*n
for e in E.split():
    u, v = map(int, e.split("-"))
    assert u < v and not (A[u] >> v & 1)
    A[u] |= 1 << v
    A[v] |= 1 << u
seen = 1
for _ in range(n):
    for i in range(n):
        if seen >> i & 1:
            seen |= A[i]
deg = [a.bit_count() for a in A]
assert seen == V and min(deg) == 1 and deg.count(1) == 1
N2 = 0
for i in range(n):
    if deg[i] == 2:
        N2 |= A[i]
assert all(not (N2 >> i & 1 and A[i] & N2) for i in range(n))

@lru_cache(None)
def matching(S):
    if not S:
        return 0
    i = S.bit_length() - 1
    T = S ^ (1 << i)
    return max([matching(T)] + [1 + matching(T ^ (1 << j))
             for j in range(i) if T & A[i] & (1 << j)])

def valid(D):
    return all(D >> i & 1 or (D & A[i]).bit_count() >= 2 for i in range(n))

gamma, D = min((D.bit_count(), D) for D in range(V+1) if valid(D))
assert (gamma, matching(V)) == (11, 9)
print(gamma, matching(V), [i for i in range(n) if D >> i & 1])
