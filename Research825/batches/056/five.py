"""331. Ordered five-cover counts. Graph edges are unordered vertex pairs."""
from collections import Counter
from itertools import combinations,combinations_with_replacement,product
from math import factorial,prod

def matchings(E):
    V=set().union(*E)
    assert all(sum(x in e for e in E)==3 for x in V)
    def rec(U):
        if not U:
            yield frozenset()
            return
        x=min(U)
        for e in E:
            if x in e and e<=U:
                for m in rec(U-e):
                    yield m|{e}
    return list(rec(V))

def hist(E):
    H=Counter()
    for M in combinations_with_replacement(matchings(E),5):
        h=Counter(e for m in M for e in m)
        if len(h)==len(E):
            assert max(h.values())<=3
            H[sum(x==3 for x in h.values())]+=120//prod(factorial(k) for k in Counter(M).values())
    return dict(sorted(H.items()))

K=set(map(frozenset,combinations(range(4),2)))
P={frozenset(e) for i in range(5) for e in [(i,(i+1)%5),(i,i+5),(i+5,(i+2)%5+5)]}
assert len(matchings(P))==6
assert all(sum(e in m for m in matchings(P))==2 for e in P)
assert all(len(u&v)==1 for u,v in combinations(matchings(P),2))
def splice(H,T):
    n=max(set().union(*H))+1
    e=frozenset([0,1])
    assert e in H and e in T
    return (H-{e})|{frozenset(n+x for x in f) for f in T-{e}}|{frozenset((i,i+n)) for i in range(2)}

def predict(G,diamond):
    return sum((14,6,2)[r-1] if diamond else 48*(r<3)
               for M in product(matchings(G),repeat=5)
               if frozenset().union(*M)==G
               for r in [sum(frozenset((0,1)) in m for m in M)])

for G in [K,P]:
    print('331 vertices, triple histogram',len(set().union(*G)),hist(G))
    for T in [K,P]:
        H=splice(G,T)
        actual=sum(hist(H).values())
        assert actual==predict(G,T==K)
        print('331 splice vertices, ordered covers',len(set().union(*H)),actual)
