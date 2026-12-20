"""Normal closures in affine groups over F3 and F9, plus a parameter sieve."""
from math import isqrt

def affine_normals(v):
    # F9 as F3[i], i^2=-1. The first three codes represent F3.
    def add(a,b):
        return (a%3+b%3)%3 + 3*((a//3+b//3)%3)
    def mul(a,b):
        x,y=a%3,a//3
        z,w=b%3,b//3
        return (x*z-y*w)%3 + 3*((x*w+y*z)%3)
    el=[(a,b) for a in range(1,v) for b in range(v)]
    ix={e:i for i,e in enumerate(el)}
    n=len(el)
    T=[[ix[mul(a,c),add(mul(a,d),b)] for c,d in el] for a,b in el]
    inv=[row.index(0) for row in T]
    assert all(T[inv[g]][g]==0 for g in range(n))
    orbits={frozenset(T[T[g][h]][inv[g]] for g in range(n)) for h in range(n)}
    lattice={frozenset([0])}
    todo=list(lattice)
    while todo:
        H=todo.pop()
        for C in orbits:
            if C<=H:
                continue
            generators=C|H
            K={0}
            stack=[0]
            while stack:
                x=stack.pop()
                for y in generators:
                    z=T[x][y]
                    if z not in K:
                        stack.append(z)
                        K.add(z)
            if K not in lattice:
                lattice.add(frozenset(K))
                todo.append(frozenset(K))
    for H in lattice:
        assert all(C<=H or C.isdisjoint(H) for C in orbits)
    return sorted(map(len,lattice))

for v,q in ((3,5),(9,17)):
    sizes=affine_normals(v)
    m=v-1
    assert sizes==[1]+[v*(1<<j) for j in range(m.bit_length())]
    assert sum(sizes)*(q+1)==2*v*m*q
    print('485',v,sizes,'cyclic factor',q,'order',v*m*q)

# Relax the prime-power and irreducibility conditions on v.
primes=[q for q in range(3,256,2) if all(q%d for d in range(2,isqrt(q)+1))]
hits=[]
trials=0
for k in range(1,13):
    m=1<<k
    for j in range(1,129):
        v=m*j+1
        for q in primes:
            for a in range(1,7):
                trials+=1
                if (1+v*(2*m-1))*((q**(a+1)-1)//(q-1))==2*v*m*q**a:
                    hits.append((k,v,q,a))
print('485 relaxed trials',trials,'hits',hits)
assert hits==[(1,3,5,1),(3,9,17,1)]
