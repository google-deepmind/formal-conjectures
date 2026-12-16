"""ID 276. Construct and check an octic requiring eight polynomial squares."""
from itertools import product, combinations_with_replacement
from math import gcd
from hashlib import sha256

def monomials(d):
    return [t for t in product(range(d+1),repeat=3) if sum(t)<=d]

def rank_rows(rows, p):
    echelon = {}
    for row in rows:
        a = [x%p for x in row]
        while any(a):
            k = next(i for i,v in enumerate(a) if v)
            if k not in echelon:
                inv = pow(a[k],-1,p)
                echelon[k] = [x*inv%p for x in a]
                break
            a = [(x-a[k]*y)%p for x,y in zip(a,echelon[k])]
    return echelon

def certificate():
    m, t = monomials(4), monomials(8)
    ix = {v:i for i,v in enumerate(t)}
    # Stable deterministic points, no random state.
    pts = [tuple(z%17-8 for z in sha256(str(i).encode()).digest()[:3])
           for i in range(27)]
    A = [[x**i*y**j*z**k for i,j,k in m] for x,y,z in pts]
    p = 1000003
    assert all(p%d for d in range(2,1001))
    piv = list(rank_rows(A,p))
    assert len(piv)==27
    free = [i for i in range(len(m)) if i not in piv]
    # Fraction-free elimination of the pivot columns over the integers.
    B = [row[:] for row in A]
    for i,k in enumerate(piv):
        r = next(j for j in range(i,len(B)) if B[j][k])
        B[i], B[r] = B[r], B[i]
        for j in range(len(B)):
            if j != i and B[j][k]:
                b = [B[i][k]*x-B[j][k]*y for x,y in zip(B[j],B[i])]
                g = gcd(*b)
                B[j] = [x//g for x in b]
    forms = []
    for q in free:
        v = [0]*len(m)
        v[q] = 1
        for i,k in enumerate(piv):
            d = B[i][k]//gcd(B[i][k],B[i][q]*v[q])
            v = [z*d for z in v]
            v[k] = -B[i][q]*v[q]//B[i][k]
        assert v[q] and all(sum(x*y for x,y in zip(row,v))==0 for row in A)
        forms.append(v)
    for pt in pts:
        J = []
        for v in forms:
            row = []
            for axis in range(3):
                x = 0
                for coeff,e in zip(v,m):
                    if e[axis]:
                        term = coeff*e[axis]
                        for r,t0 in enumerate(pt):
                            term *= t0**(e[r]-(axis==r))
                        x += term
                row.append(x)
            J.append(row)
        assert len(rank_rows(J,p)) == 3
    print("full Jacobian rank at",len(pts),"points")
    for d in (1,2):
        basis = monomials(d)
        syz = []
        for v in forms:
            for a in basis:
                row = [0]*len(t)
                for b,y in zip(m,v):
                    row[ix[tuple(k+l for k,l in zip(a,b))]] = y
                syz.append(row)
        rank = len(rank_rows(syz,p))
        # Evaluation still has rank 27, bounding rank above in characteristic zero.
        assert rank == len(monomials(d+4))-27
        print("degree at most",d,"syzygy dimension",len(syz)-rank)
    rows = []
    f = [0]*len(t)
    for i,j in combinations_with_replacement(range(len(forms)),2):
        c = [0]*len(t)
        for a,x in zip(m,forms[i]):
            for b,y in zip(m,forms[j]):
                c[ix[tuple(k+l for k,l in zip(a,b))]] += x*y
        if i==j:
            f = [x+y for x,y in zip(f,c)]
        rows.append(c)
    assert len(forms)==8 and len(rank_rows(rows,p))==36
    assert any(v and sum(e)==8 for e,v in zip(t,f))
    print("ranks",len(piv),len(rows),"terms",sum(bool(v) for v in f))
    print("SHA256 of comma-separated coefficients",sha256(','.join(map(str,f)).encode()).hexdigest())
    return pts, m, forms, t, f

if __name__ == "__main__":
    certificate()
