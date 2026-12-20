"""Small loops and finite class witnesses for the product reduction."""
from itertools import permutations, product
from collections import Counter
from functools import cache

def classify(n):
    v=tuple(range(n))
    choices=[[p for p in permutations(v) if p[0]==i and all(x!=y for x,y in enumerate(p))] for i in v]
    def tables(rows):
        if len(rows)==n:
            yield rows
            return
        for p in choices[len(rows)]:
            if all(all(x!=y for x,y in zip(p,r)) for r in rows):
                yield from tables(rows+[p])
    @cache
    def comp(p,q):
        return tuple(p[j] for j in q)
    def inner(table):
        inv=[tuple(p.index(j) for j in v) for p in table]
        gen={comp(inv[t[a]],comp(t,table[a])) for t in table+list(zip(*table)) for a in v}
        assert all(g[0]==0 for g in gen)
        S={v}
        for g in sorted(gen):
            if g in S:continue
            R=list(S)+[g]
            queue=list(S)
            for x in queue:
                for h in R:
                    p=comp(h,x)
                    if p not in S:
                        S.add(p)
                        queue.append(p)
        return S
    @cache
    def describe(S):
        Z={h for h in S if all(comp(h,g)==comp(g,h) for g in S)}
        Z2={h for h in S if all(any(comp(h,g)==comp(t,comp(g,h)) for t in Z) for g in S)}
        assert len(Z2)==len(Z)
        return len(Z)
    counts=Counter()
    for t in tables([v]):
        S=inner(t)
        z=describe(frozenset(S))
        counts[len(S),z]+=1
        if z==len(S) and z>1:
            assert z==len(S)==4
            def central(a):
                return all(t[x][a]==t[a][x] and t[x][t[y][a]]==t[t[x][y]][a] and
                           t[x][t[a][y]]==t[t[x][a]][y] and t[a][t[x][y]]==t[t[a][x]][y]
                           for x,y in product(v,repeat=2))
            assert any(all((f[x]+f[y])%3==f[t[x][y]] for x,y in product(v,repeat=2))
                       and all(central(x) for x in v if f[x]==0) for f in sorted(set(permutations((0,0,1,1,2,2)))))
        if len(S)==1:
            assert len(S)==1
            assert all(t[x][y]==t[y][x] and t[x][t[y][w]]==t[t[x][y]][w] for x,y,w in product(v,repeat=3))
    print("528 order, table count, (inner order,center order):count",n,sum(counts.values()),sorted(counts.items()))
    return sum(counts.values())
assert list(map(classify,range(1,7)))==[1,1,1,4,56,9408]
