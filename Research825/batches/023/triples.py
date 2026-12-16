"""ID 118. Deterministic clique search and exact scale arithmetic."""
from fractions import Fraction as F
from itertools import product, combinations

def beats(x,y):
    return sum(a>b for a,b in zip(x,y)) >= 2

def compatible(x,y):
    return beats(x,y) or beats(y,x)

def solve(n):
    points=list(product(range(n),repeat=3))
    adj=[sum(1<<j for j,y in enumerate(points) if compatible(x,y)) for x in points]
    best=[]
    def extend(prefix,candidates):
        if len(prefix)>len(best):
            best[:]=prefix
        order=[]
        colors=[]
        todo=candidates
        r=0
        while todo:
            r+=1
            color=todo
            while color:
                bit=color & -color
                i=bit.bit_length()-1
                todo ^= bit
                color &= ~(bit | adj[i])
                order.append(i)
                colors.append(r)
        for i,k in zip(reversed(order),reversed(colors)):
            if len(prefix)+k <= len(best):
                return
            extend(prefix+[points[i]],candidates & adj[i])
            candidates ^= 1<<i
    extend([], (1<<len(points))-1)
    assert all(compatible(x,y) for x,y in combinations(best,2))
    return best

def tensor(S,n):
    return [tuple(n*a+b for a,b in zip(x,y)) for x,y in product(S,repeat=2)]

assert F(11,10)**2*F(6,5)*F(5,8)<1
assert F(3*64**4,24*64**4)==F(1,8)
assert compatible((0,2,0),(1,0,2)) and not compatible((0,1,0),(0,0,1))
for n in range(6):
    S=solve(n)
    T=tensor(S,n)
    assert len(set(T))==len(S)**2
    assert all(compatible(x,y) for x,y in combinations(T,2))
    print('118 side, maximum, tensor size, witness',n,len(S),len(T),S)
