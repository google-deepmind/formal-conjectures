"""ID 255. Exact integral ideal certificate and finite growth constraints."""
from itertools import product

# A monomial is a sorted word in one-letter indeterminates.
def plus(*terms):
    out = {}
    for term in terms:
        for m,c in term.items():
            out[m] = out.get(m,0) + c
    return {m:c for m,c in out.items() if c}

def times(*terms):
    out = {"":1}
    for term in terms:
        nxt = {}
        for m,c in out.items():
            for n,d in term.items():
                k = "".join(sorted(m+n))
                nxt[k] = nxt.get(k,0) + c*d
        out = {m:c for m,c in nxt.items() if c}
    return out

def neg(p):
    return {k:-v for k,v in p.items()}

def sub(p,q):
    return plus(p,neg(q))

def square(p):
    return times(p,p)

def certificate():
    one = {"":1}
    a,b,x,y,z,w,u,v,s,t,h,f,g,i,j = ({k:1} for k in "abxyzwuvsthfgij")
    def q(X,Y,Z):
        return plus(square(X),times(a,square(Y)),times(b,square(Z)))
    U = plus(times(x,z),times(a,y,w))
    V = sub(times(y,z),times(x,w))
    Z = q(z,w,{})
    P = plus(q(x,y,{}),times(b,Z))
    assert q(U,V,Z) == times(P,Z)
    B = plus(times(i,u),times(j,v))
    C = sub(plus(times(s,f),times(t,g)),times(b,B))
    # Each pair is (multiplier, generator). Derive 1 without using any division.
    terms = [
        (one,sub(one,plus(times(u,x),times(v,y),times(s,z),times(t,w)))),
        (u,sub(x,times(i,q(x,y,{})))),
        (v,sub(y,times(j,q(x,y,{})))),
        (s,sub(z,times(f,q(z,w,{})))),
        (t,sub(w,times(g,q(z,w,{})))),
        (C,sub(Z,times(h,q(U,V,Z)))),
        (plus(B,times(C,h,Z)),P),
    ]
    expanded = [times(m,r) for m,r in terms]
    assert plus(*expanded) == one
    # A sign mistake should be detected.
    assert plus(*expanded,neg(expanded[-1])) != one
    print("255 ideal generators / expanded terms / max degree / sum",
          len(terms),sum(map(len,expanded)),max(len(k) for e in expanded for k in e),plus(*expanded))

def restricted_forms():
    # Test all ternary normalized forms over the 81-element field using V_1.
    # F3[t]/(t^4+t+2), base-3 codes for coefficients from degree 0 upward.
    def code(coef):
        return sum((c%3)*3**i for i,c in enumerate(coef))
    def digits(x):
        return [(x//3**i)%3 for i in range(4)]
    def mul(x,y):
        a,b = digits(x),digits(y)
        c = [0]*7
        for i,j in product(range(4), repeat=2):
            c[i+j] += a[i]*b[j]
        for k in range(6,3,-1):
            c[k-4] -= 2*c[k]
            c[k-3] -= c[k]
        return code(c[:4])
    F = range(81)
    M = [[mul(x,y) for y in F] for x in F]
    assert all(1 in M[x] for x in range(1,81))  # verify the field
    add = [[code([i+j for i,j in zip(digits(x),digits(y))]) for y in F] for x in F]
    minus = [code([-i for i in digits(x)]) for x in F]
    dims = {}
    for a,b in product(F,repeat=2):
        V = {add[i][add[M[j][a]][M[k][b]]] for i,j,k in product(range(3),repeat=3)}
        S = {M[x][x] for x in V}
        isotropic = any(minus[add[M[a][y]][M[b][z]]] in S
                   for y,z in product(S,repeat=2) if y or z)
        assert isotropic or len(V) == 9
        key = (len(V), isotropic)
        dims[key] = dims.get(key,0)+1
    print("255 F81 ternary pairs by size of V1", sorted(dims.items()))
    for n in (13,15):
        print("255 required coefficient degree at stage 5, p=3 or 5",n,(n*6+1)//2)

if __name__ == "__main__":
    certificate()
    restricted_forms()
