"""Directed split intervals for the sorted Markov equation. Requires SymPy."""
from math import isqrt,prod
from sympy import factorint
def tree(bound):
    todo=[(1,1,1),(1,1,2),(1,2,5)]
    out=[]
    while todo:
        a,b,c=todo.pop()
        if c>bound:continue
        assert 1<=a<=b<=c and a*a+b*b+c*c==3*a*b*c
        out.append((a,b,c))
        if c>=5:
            assert c>(3*a-1)*b
            todo.extend(((a,c,3*a*c-b),(b,c,3*b*c-a)))
    return sorted(out,key=lambda t:t[2])

C=10**18
triples=tree(C)
assert len({c for a,b,c in triples})==len(triples)
small=[c for a,b,c in triples if 2*c*c<C]
cert=queries=unfiltered=empty=0
worst=(0,0)
residues=0
for a,b,c in triples[2:]:
    P=[p**e for p,e in factorint(c).items() if p!=2]
    d=prod(P)
    r=1 if c%2 else 2
    assert r*d==c
    splits=[1]
    for q in P:splits+=[v*q for v in splits]
    intervals=[]
    cap=isqrt((c-1)//2)
    for u in splits:
        v=d//u
        low=1
        high=min(cap,(b*c+r*v*v-1)//(3*r*v*v))
        if low<=high:
            A=b*pow(a,-1,u*u)%(u*u)
            B=a*pow(b,-1,v*v)%(v*v)
            slope=A+u*u*((B-A)*pow(u*u,-1,v*v)%(v*v))
            assert 0<=slope<d*d
            assert (a*slope-b)%(u*u)==(b*slope-a)%(v*v)==0
            intervals.append((low,high,slope,u))
    empty+=not intervals
    xs=[x for x in small if x!=a and x<=cap]
    unfiltered+=len(xs)
    keep=[x for x in xs if any(l<=x<=h and (r*u*u<b*x or (3*x-1)*r*u*u<a*c) for l,h,slope,u in intervals)]
    cert+=not keep
    queries+=len(keep)
    worst=max(worst,(len(keep),c))
    for x in keep:
        for lo,hi,slope,u in intervals:
            if lo<=x<=hi and (r*u*u<b*x or (3*x-1)*r*u*u<a*c):
                y=(slope*x)%(d*d)
                if x<=y and (3*x-1)*y<c<3*x*y and (r==1 or x%2==y%2==1):
                    residues+=1
                    assert x*x+y*y+c*c==3*x*y*c
        D=(3*x*c)**2-4*(x*x+c*c)
        if D<0 or isqrt(D)**2!=D:continue
        for sign in (-1,1):
            t=3*x*c+sign*isqrt(D)
            assert t%2 or not (2*x<=t<=2*c)
assert residues==0
print('509 sorted triples',len(triples),'nonexceptional',len(triples)-2)
print('509 empty unions',empty,'no alternate first entry after filtering',cert)
print('509 alternative queries before/after',unfiltered,queries,'worst',worst)
print('509 surviving residues',residues)
