"""Finite triangular rings over F2 with two truncated polynomial diagonals."""
from itertools import product

def mul(x,y,n):
    v=0
    while y:
        if y&1:
            v ^= x
        x <<= 1
        y >>= 1
    return v & ((1<<n)-1)

def check(a,b,c):
    def times(x,y):
        p,q,r=x
        s,t,u=y
        return mul(p,s,a),mul(p,t,c)^mul(q,u,c),mul(r,u,b)
    def plus(x,y):
        return tuple(i^j for i,j in zip(x,y))
    def ideal(i,j,k):
        return set(product(*(range(0,1<<n,1<<m)
                             for n,m in [(a,i),(c,j),(b,k)])))
    zero=(0,0,0)
    one=(1,0,1)
    ring=ideal(0,0,0)
    units={x for x in ring if any(times(x,y)==one and times(y,x)==one for y in ring)}
    radical={x for x in ring if all(plus(one,times(y,x)) in units for y in ring)}
    assert radical==ideal(1,0,1)
    power=ring
    for n in range(1,max(a,b,c+1)+1):
        products={times(x,y) for x in power for y in radical}
        power={zero}
        for z in products:
            if z not in power:
                power |= {plus(z,t) for t in power}
        assert power==ideal(n,n-1,n)
        if power=={zero}:
            assert n==max(a,b,c+1)
    assert power=={zero}
    return len(ring),len(radical)

records=[check(a,b,c) for a,b in product(range(1,4),repeat=2) for c in range(1,min(a,b)+1)]
print("472 triples, ring and radical sizes counted with multiplicity",len(records),
      sum(p for p,q in records),sum(q for p,q in records))
