"""ID 378. Exhaustive minor coupling on cycles of rational rotations."""
from itertools import product, combinations
from functools import lru_cache
from collections import defaultdict

def run(n, imaginary, balanced=False):
    c,d,den = (1,1,2) if balanced else (3,4,25)
    indices = tuple(range(n))
    xs = list(zip(indices[::2], indices[1::2]))
    ys = [(b,(b+1)%n) for a,b in xs]

    def layer(blocks):
        mat = [[0]*n for _ in indices]
        law = []
        for i,j in blocks:
            mat[i][i] = mat[j][j] = c
            mat[i][j], mat[j][i] = d,-d
        for flips in product([False,True],repeat=len(blocks)):
            p, w = list(indices),1
            for (i,j), flip in zip(blocks,flips):
                if flip:
                    p[i],p[j] = j,i
                w *= d*d if flip else c*c
            law.append((p,w,(-1)**sum(flips)))
        return mat,law

    a, la = layer(xs)
    b, lb = layer(ys)
    # Gaussian integer components, denominator den
    def entry(i,j):
        x = a[i][0]*b[0][j]
        y = sum(a[i][k]*b[k][j] for k in indices[1:])
        return (y,x) if imaginary else (y+x,0)
    z = [[entry(i,j) for j in indices] for i in indices]
    law = [(tuple(q[p[i]] for i in indices), w*v,sg*sh) for p,w,sg in la for q,v,sh in lb]
    assert sum(w for p,w,_ in law) == den**n

    @lru_cache(None)
    def det(rows,cols):
        if not rows:
            return 1,0
        x,y = 0,0
        for k,j in enumerate(cols):
            u,v = z[rows[0]][j]
            if u or v:
                r,s = det(rows[1:],cols[:k]+cols[k+1:])
                x += (-1)**k*(u*r-v*s)
                y += (-1)**k*(u*s+v*r)
        return x,y

    # Calibrate sign by the transversal of even indices.
    ev = indices[::2]
    x,y = det(ev,ev)
    eps = 0 if imaginary else (1 if x*x+y*y else -1)
    if balanced:
        law = [(p,w+eps*sg,sg) for p,w,sg in law]
        assert min(w for p,w,_ in law) >= 0 and sum(w for p,w,_ in law) == den**n
    failures = [0]*(n+1)
    count = 0
    for k in range(n+1):
        for rows in combinations(indices,k):
            weights = defaultdict(int)
            for p,w,_ in law:
                weights[tuple(sorted(p[i] for i in rows))] += w
            for cols in combinations(indices,k):
                x,y = det(rows,cols)
                count += 1
                if (x*x+y*y)*den**n != weights[cols]*den**(2*k):
                    failures[k] += 1
    assert [k for k,t in enumerate(failures) if t] == ([] if imaginary or balanced else [n//2])
    print("378 n, imaginary, balanced correction, checked, discrepancies by order",n,imaginary,balanced,count,failures)

for size in [4,6,8,10]:
    run(size,True)
    run(size,False)
    run(size,False,True)
