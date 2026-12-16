"""ID 216. Exact lengths in the four-generator coordinate sector modulo six."""
from itertools import product, combinations
from collections import Counter

pairs=list(combinations(range(4),2))

def wedge(a,b,p):
    return tuple((a[i]*b[j]-a[j]*b[i])%p for i,j in pairs)

def plus(v,w,p):
    return tuple((i+j)%p for i,j in zip(v,w))

def atlas(p):
    z=(0,)*6
    V=list(product(range(p),repeat=4))
    simple={wedge(a,b,p):(a,b) for a in V for b in V}
    best={z:[]}
    for v,w in simple.items():
        best.setdefault(v,[w])
    for v,w in simple.items():
        for u,t in simple.items():
            y=plus(v,u,p)
            if y not in best:
                best[y]=[w,t]
    assert len(best)==p**6
    for v,terms in best.items():
        a,b,c,d,e,f=v
        assert (len(terms)<2)==((a*f-b*e+c*d)%p==0)
    return best

def join(a,b):
    return tuple((3*x+4*y)%6 for x,y in zip(a,b))

small,large=atlas(2),atlas(3)
counts=Counter()
zero=((0,)*4,)*2
for x,X in small.items():
    for y,Y in large.items():
        k=max(len(X),len(Y))
        out=(0,)*6
        for (u,v),(s,t) in zip(X+[zero]*(k-len(X)),Y+[zero]*(k-len(Y))):
            out=plus(out,wedge(join(u,s),join(v,t),6),6)
        assert out==join(x,y)
        counts[k]+=1
assert sum(counts.values())==6**6
print('216 coordinate classes modulo 6 by exact length',sorted(counts.items()))
