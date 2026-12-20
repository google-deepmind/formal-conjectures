"""Finite discrete analogue of periodic folding. No planar area inference."""
from itertools import product,combinations

def turn(z,j):
    x,y=z
    for _ in range(j):
        x,y=-y,x
    return x,y

def paths():
    for word in product(range(4),repeat=4):
        x=y=0
        path=[(x,y)]
        for j in word:
            a,b=turn((1,0),j)
            x+=a
            y+=b
            path.append((x,y))
        yield path

def solve(n):
    tile=list(product(range(n),repeat=2))
    def bit(x,y):
        return 1<<((x%n)*n+y%n)
    def orbit(path):
        result=set()
        for j in range(4):
            q=[turn(p,j) for p in path]
            for a,b in tile:
                result.add(sum({bit(x+a,y+b) for x,y in q}))
        return tuple(sorted(result))
    tests=sorted(set(map(orbit,paths())),key=lambda t:-t[0].bit_count())
    def optimal():
        for k in range(1,n*n+1):
            # A nonempty mask may be translated to contain the origin.
            for rest in combinations(range(1,n*n),k-1):
                m=1+sum(1<<j for j in rest)
                if all(any(m&r==r for r in t) for t in tests):
                    return m
    m=optimal()
    window={(x+i,y+j) for x,y in tile for i,j in product(range(-2,3),repeat=2)
            if abs(i)+abs(j)<=2}
    lifts=[{(x,y) for x,y in window if bit(x+a,y+b)&m} for a,b in tile]
    assert sum(map(len,lifts))==len(window)*m.bit_count()
    X=min(lifts,key=len)
    for path in paths():
        ok=False
        for j in range(4):
            q=[turn(z,j) for z in path]
            i,k=q[2]
            if any(all((x-i+a,y-k+b) in X for x,y in q) for a,b in tile):
                ok=True
                break
        assert ok
    print('523 lattice side, test orbits, optimum, mask, window, best lift',n,len(tests),m.bit_count(),m,len(window),len(X))

for n in (3,4):
    solve(n)
