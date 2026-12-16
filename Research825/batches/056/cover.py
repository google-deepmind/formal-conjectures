"""ID 330. Count extendable port sequences on labelled cycles."""
from collections import Counter
from math import comb

pairs=[s for s in range(64) if s.bit_count()==2]
adj={s:[t for t in pairs if not s&t] for s in pairs}

def direct(n):
    counts=Counter()
    def go(E):
        if len(E)==n:
            if not E[-1]&E[0]:
                counts[tuple(63^x^y for x,y in zip(E[-1:]+E[:-1],E))]+=1
            return
        for t in adj[E[-1]]:
            go(E+[t])
    for s in pairs:
        go([s])
    return counts

# Hold first internal edge fixed, then multiply by 15 by symmetry.
d=Counter({(3,3,63):1})
for n in range(2,31):
    step=Counter()
    for (s,u,v),z in d.items():
        for t in adj[s]:
            step[(t,u&t if n%2 else u,v if n%2 else v&t)]+=z
    d=step
    if n<3:
        continue
    hist=Counter()
    for (s,u,v),z in d.items():
        if s&3:
            continue
        r=1 if n%2 else comb(u.bit_count()+v.bit_count(),u.bit_count())
        hist[r]+=15*z
    assert sum(hist.values())==6**n+5*(-3)**n+9
    assert all(z%r==0 for r,z in hist.items())
    port=Counter({r:z//r for r,z in hist.items()})
    if n<=6:
        C=direct(n)
        assert Counter(C.values())==port
        if n==5:
            P=sum(c*C[tuple(w[i] for i in [0,2,4,1,3])] for w,c in C.items())
            assert P==720
            print('330 Petersen',P)
        if n==6:
            assert (3,3,12,12,48,48) not in C
    if n<=8 or n in (16,30):
        print('330 length port-words fibres',n,sum(port.values()),sorted(port.items()))
