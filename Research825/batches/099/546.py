"""Finite witness transfer and multiplicity audit. No undecidability oracle."""
from itertools import product
from collections import Counter

def build(k,u):
    h='0'*k+'az'
    return ((h,'0'),('a','0'),(h,'az'),('a','az'+''.join(h if x=='b' else 'a' for x in u)))

def encode(t):
    return ''.join({'0':'00','a':'01','z':'10'}[x] for x in t)

def check(T,w):
    if not w or any(i<0 or i>=len(T) for i in w):
        return False
    return ''.join(T[i][0] for i in w)==''.join(T[i][1] for i in w)

def code(T):
    return tuple((encode(x),encode(y)) for x,y in T)

def visit(T,n,a='',b='',w=()):
    if n==0:
        if a==b: yield w
        return
    for i,(p,q) in enumerate(T):
        x,y=a+p,b+q
        if x.startswith(y) or y.startswith(x):
            yield from visit(T,n-1,x,y,w+(i,))

def counts(k,u):
    return u.count('b')+1,u.count('c')-1,len(u)//k-1,1

examples=0
for k in range(1,8):
    for v in product('bc',repeat=2*k):
        if v[k-1]!='c': continue
        u=''.join(v)
        T=build(k,u)
        S=code(T)
        assert len(set(S))==4 and all(x and y for x,y in S)
        w=tuple(int(x=='c') for x in 'b'+u[:k-1])+(3,)+tuple(int(x=='c') for x in u[k:])+(2,)
        assert check(T,w) and check(S,w)
        assert tuple(w.count(i) for i in range(4))==counts(k,u)
        assert not check(S,w+(4,)) and not check(S,())
        examples+=1
print('546 explicit shortest matches q=2',examples)
stats=Counter()
for k in range(1,4):
    q=3
    for v in product('bc',repeat=k*q):
        if v[k-1]!='c': continue
        u=''.join(v)
        T=build(k,u)
        L=(k+1)*q
        words=list(visit(T,L))
        assert words==list(visit(code(T),L))
        for w in words:
            assert tuple(w.count(i) for i in range(4))==counts(k,u)
        stats[bool(words)]+=1
print('546 q=3 inputs with and without base-length witness',stats[True],stats[False])
assert not list(visit(build(1,'cbc'),6))
