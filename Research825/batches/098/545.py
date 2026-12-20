"""Finite PCP for a one-sided marker. Empty words and duplicate tiles included."""
from itertools import product, combinations_with_replacement
from math import gcd
from collections import Counter

def concrete(T, idx):
    return bool(idx) and all(0<=i<len(T) for i in idx) and len({
        ''.join(T[i][j] for i in idx) for j in (0,1)}) == 1

def marker(T):
    if len(T)!=3: return ()
    for m in "01":
        diffs=[a.count(m)-b.count(m) for a,b in T]
        if min(diffs)<0<max(diffs): continue
        U,A={},{}
        for i,(a,b) in enumerate(T):
            if diffs[i]: continue
            x,y=a.split(m),b.split(m)
            if len(x)==1: U[i]=len(a)-len(b)
            elif x[1:-1]==y[1:-1]:
                A[i]=(len(x[0])-len(y[0]),len(x[-1])-len(y[-1]))
        for i,u in U.items():
            if not u: return (i,)
            for j,v in U.items():
                if u>0>v:
                    g=gcd(u,v)
                    return (i,)*(-v//g)+(j,)*(u//g)
        def fill(d):
            out={0:()}
            for _ in range(abs(d)):
                if d in out: break
                out.update({k+v:path+(i,) for k,path in list(out.items()) for i,v in U.items()
                            if min(0,d)<=k+v<=max(0,d)})
            return out.get(d)
        # A simple path may have three anchors only if there are no unary tiles.
        if len(A)==3:
            from itertools import permutations
            for k in (1,2,3):
                for v in permutations(A,k):
                    if concrete(T,v): return v
            return ()
        for i,(l,r) in A.items():
            a,b=fill(-l),fill(-r)
            if a is None: continue
            if b is not None: return a+(i,)+b
            for j,(s,t) in A.items():
                mid,end=fill(-r-s),fill(-t)
                if i!=j and mid is not None and end is not None:
                    return a+(i,)+mid+(j,)+end
        return ()
    return None

assert marker([])==() and marker([('','')]*4)==()
W=[''.join(w) for k in range(3) for w in product('01',repeat=k)]
stats=Counter()
for T in combinations_with_replacement(product(W,repeat=2),3):
    w=marker(T)
    L=max(len(x) for u in T for x in u)
    B=max(2,2*L-1)
    shortest=next((k for k in range(1,B+1) if any(concrete(T,v)
                  for v in product(range(3),repeat=k))),0)
    if w is None:
        stats['outside_yes_by_bound' if shortest else 'outside_unknown']+=1
        continue
    assert bool(w)==bool(shortest)
    if w: assert len(w)<=B and concrete(T,w)
    stats['yes' if w else 'no']+=1
print('545 all triples modulo tile permutation',sum(stats.values()),sorted(stats.items()))
T=(('1','10'),('1','01'),('00',''))
assert marker(T)==(0,2,1) and concrete(T,marker(T))
for L in range(2,101):
    T=(('0'*L,''),('','0'*(L-1)),('1',''))
    w=marker(T)
    assert len(w)==2*L-1 and concrete(T,w)
hard=(('0','01'),('10','1'),('11','0'))
assert marker(hard) is None
print('545 sharp family through L=100, two-anchor witness and domain checks passed')
for L in range(2,101):
    T=(('0'*(L-1),'0'*L),('0'*L,'1'*L),('1'*L,'1'*(L-1)))
    assert marker(T) is None and concrete(T,(0,)*L+(1,)+(2,)*L)
print('545 mixed-sign obstruction verified at L=2..100')

T=(('10','1'),('100','01'),('1','001'))
assert marker(T)==(0,1,2) and concrete(T,marker(T))
print('545 three-anchor regression passed')
