"""Partial matching + greedy conflict criterion. Exact rational arithmetic."""
from fractions import Fraction as F
from itertools import combinations, permutations,product
from math import comb

def weight(edges,M):
    mate={x:y for a,b in M for x,y in [(a,b),(b,a)]}
    keep=[e for e in edges if not any(a in e and b in e for a,b in M)]
    val=F(0)
    for e in keep:
        r=len(e-set(mate))
        if not r:
            val+=F(2,2**len(e))
            continue
        for f in keep:
            if len(e&f)!=1 or e&f&set(mate):
                continue
            s=len(f-set(mate))
            c=sum(mate[x] in f for x in e if x in mate)
            val+=F(1,2**(len(e)+len(f)-r-s-c)*(r+s-1)*comb(r+s-2,r-1))
    return len(keep),val

def check(edges,v,M):
    free=set(range(v))-set().union(*M)
    def agrees(e,d,t):
        return all(d[x]==t for x in e)
    total=bad=witness=0
    for bits in product(range(2),repeat=len(M)):
        pre={x:u for (a,b),t in zip(M,bits) for x,u in [(a,t),(b,1-t)]}
        for order in permutations(free):
            total+=1
            color=pre.copy()
            for x in order:
                color[x]=0
                if any(x in e and e<=color.keys() and agrees(e,color,0) for e in edges):
                    color[x]=1
            bad+=any(len({color[x] for x in e})==1 for e in edges)
            pos={x:i for i,x in enumerate(order)}
            for e in edges:
                if not e&free:
                    witness+=len({pre[x] for x in e})==1
                    continue
                if not agrees(e-free,pre,0):
                    continue
                a=max(e&free,key=pos.get)
                for f in edges:
                    if f&free and agrees(f-free,pre,1) and a==min(f&free,key=pos.get):
                        witness+=1
    assert F(witness,total)==weight(edges,M)[1] and bad<=witness
    return bad,total
E=[{i,(i+1)%7,(i+3)%7} for i in range(7)]
for M in [[],[(0,1)],[(0,1),(2,3)],[(0,1),(2,3),(4,5)]]:
    bad,total=check(E,7,M)
    assert bad==total
    print("554 Fano",len(M),"keep,bound",weight(E,M),"bad,total",bad,total)
M=[(0,1),(2,3)]
full=[set(e) for e in combinations(range(7),3)]
forced=[e for e in full if any({a,b}<=e for a,b in M)]
for extra in combinations([e for e in full if e not in forced],5):
    H=forced+list(extra)
    k,w=weight(H,M)
    if 0<w<1 and weight(H,[])[1]>1:
        bad,total=check(H,7,M)
        print("554 example",len(H),[sorted(e) for e in extra],weight(H,[])[1],k,w,bad,total)
        break
else:
    raise AssertionError
