"""Finite witness and obstruction checks. Python 3, no group libraries."""
from itertools import permutations
from collections import Counter

def fenced(I,H,K,le):
    interior = I-{H,K}
    def complements(A,B):
        return not any(le(C,A) and le(C,B) for C in I-{H}) and not any(
            le(A,C) and le(B,C) for C in I-{K})
    return bool(interior) and all(any(U != V and le(U,V) and complements(C,U) and complements(C,V)
                                    for U in interior for V in interior)
                                for C in interior)

def check(n):
    perm = list(permutations(range(n)))
    index = {x:i for i,x in enumerate(perm)}
    mul = [[index[tuple(a[t] for t in b)] for b in perm] for a in perm]
    G = frozenset(range(len(perm)))
    e = frozenset({0})
    def extend(H, x):
        S = set(H)
        Q = [x]
        while Q:
            y = Q.pop()
            if y in S:
                continue
            S.add(y)
            for z in tuple(S):
                for w in (mul[z][y], mul[y][z]):
                    if w not in S:
                        Q.append(w)
        return frozenset(S)
    groups = {e}
    todo = [e]
    while todo:
        H = todo.pop()
        unseen = set(G-H)
        while unseen:
            x = unseen.pop()
            K = extend(H,x)
            unseen.difference_update(mul[h][x] for h in H)
            if K not in groups:
                groups.add(K)
                todo.append(K)
    assert len(groups) == [0,1,2,6,30,156][n]
    inside = {K:{M for M in groups if M <= K} for K in groups}
    stats = Counter()
    for K in groups:
        for H in inside[K]:
            I = {M for M in inside[K] if H <= M}
            stats['intervals'] += 1
            if H == e and K == G:
                assert len(I) == len(groups)
            assert not fenced(I,H,K,frozenset.issubset)
            # Quotient by the core via the permutation action on left cosets.
            cosets = {frozenset(mul[x][h] for h in H) for x in K}
            kernel = frozenset(x for x in K if all(mul[x][min(C)] in C for C in cosets))
            assert kernel <= H and len(kernel) >= 1
            if kernel != e:
                stats['nontrivial_core'] += 1
            # For each K-invariant equivalence on K/H use the orbit of H as its block.
            def phi(x):
                return tuple(mul[x][min(C)] for C in cosets)
            labels = {a:C for C in cosets for a in C}
            def image(M):
                return frozenset(tuple(labels[y] for y in phi(x)) for x in M)
            images = {M:image(M) for M in I}
            assert all(len(images[M])*len(kernel)==len(M) for M in I)
            assert all((A <= B)==(images[A] <= images[B]) for A in I for B in I)
            if len(cosets) <= 6:
                # Independently enumerate partitions of the cosets and test invariance.
                def partitions(k):
                    if k == 0:
                        yield ()
                    else:
                        for f in partitions(k-1):
                            for a in range(max(f,default=-1)+2):
                                yield f+(a,)
                points = list(cosets)
                actions = [tuple(points.index(B) for B in g) for g in images[K]]
                invariant = set()
                for f in partitions(len(points)):
                    if all(all(f[i] != f[j] or f[g[i]] == f[g[j]]
                               for i in range(len(f)) for j in range(i))
                           for g in actions):
                        preimage = frozenset(x for i,C in enumerate(points)
                                              if f[i] == f[points.index(H)] for x in C)
                        assert preimage not in invariant
                        invariant.add(preimage)
                assert invariant == I
                stats['partition_checks'] += 1
    print("428/429 S",n,len(groups), "subgroups",dict(sorted(stats.items())))

if __name__ == "__main__":
    # Horizontal sum of two chains of three edges. Removing one middle
    # element destroys the fence. The endpoints alone never give a fence.
    def le(a,b):
        return a == b or a == 0 or b == 5 or (a,b) in {(1,2),(3,4)}
    assert fenced(set(range(6)),0,5,le)
    assert not fenced(set(range(6))-{3},0,5,le)
    assert not fenced({0,5},0,5,le)
    print("428/429 fence detector passed positive and negative controls")
    for n in range(1,6):
        check(n)
