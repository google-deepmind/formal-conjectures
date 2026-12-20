"""Reproduce the two-matchings construction on even orders."""
from random import Random
rng=Random(489)
tested=0
for n in range(4,82,2):
    # Walecki decomposition with one vertex at infinity.
    for l in range(1,min((n-2)//2,(n+3)//5)+1):
        for trial in range(10):
            used=[set(),set()]
            parent=list(range(n))
            def root(i):
                while parent[i]!=i:i=parent[i]
                return i
            E=set()
            for r in rng.sample(range((n-2)//2),l):
                cyc=[n-1,r]
                for i in range(1,n//2):
                    cyc.extend([(r-i)%(n-1),(r+i)%(n-1)])
                assert sorted(cyc)==list(range(n))
                edges=list(zip(cyc,cyc[1:]+cyc[:1]))
                E.update(tuple(sorted(e)) for e in edges)
                assert len(E)%n==0
                for b in range(2):
                    rng.shuffle(edges)
                    u,v=next((x,y) for x,y in edges if x not in used[b] and y not in used[b] and root(x)!=root(y))
                    used[b].update((u,v))
                    parent[root(u)]=root(v)
            assert len(E)==n*l and len(used[0])==len(used[1])==2*l
            assert len({root(v) for v in range(n)})==n-2*l
            tested+=1
print(tested,"paired cut systems")
