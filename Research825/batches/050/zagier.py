"""ID 301. Integer-relation exclusions via rational enclosures and lattices."""
from fractions import Fraction as Q
from math import lcm, prod

def zeta(s, n=520):
    den = lcm(*range(1, n+1))**s
    row = [den // j**s for j in range(1, n+1)]
    num = 0
    while row:
        assert 0 < row[0] <= den
        num = 2*num + row[0]
        row = [a-b for a,b in zip(row,row[1:])]
    factor = Q(2**(s-1), (2**(s-1)-1)*den*2**n)
    return num*factor, (num+den)*factor

def dot(a,b):
    return sum(x*y for x,y in zip(a,b))

def gram(rows):
    ortho = []
    for row in rows:
        v = list(row)
        for u in ortho:
            c = Q(dot(row,u), dot(u,u))
            v = [x-c*y for x,y in zip(v,u)]
        assert dot(v,v) > 0
        ortho.append(v)
    return ortho

def reduced(rows):
    # Only integer row additions and swaps. No quality assumption is used.
    rows = [r[:] for r in rows]
    k = 1
    while k < len(rows):
        g = gram(rows[:k])
        for u,v in reversed(list(zip(g,rows))):
            a = round(Q(dot(u,rows[k]), dot(u,u)))
            rows[k] = [x-a*y for x,y in zip(rows[k],v)]
        g = gram(rows[:k+1])
        u,v = g[-2:]
        a = Q(dot(u,rows[k]), dot(u,u))
        if dot(v,v) >= (Q(3,4)-a*a)*dot(u,u):
            k += 1
        else:
            rows[k-1], rows[k] = rows[k], rows[k-1]
            k = max(1,k-1)
    return rows

def check(terms,H):
    m = len(terms)
    scale = 2**480
    rows = []
    for i,term in enumerate(terms):
        lo,hi = [scale*prod(Z[s][j] for s in term) for j in (0,1)]
        a = round(lo)
        assert a-1 < lo <= hi < a+1
        rows.append([int(i==j) for j in range(m)] + [a])
    basis = reduced(rows)
    for v in basis:
        assert v[-1] == dot(v[:-1],[r[-1] for r in rows])
    bound = min(dot(v,v) for v in gram(basis))
    assert bound > (m+m*m)*H**2
    print("weight", sum(terms[0]), "terms", terms, "height", H,
          "squared margin bits", int(bound//((m+m*m)*H**2)).bit_length()-1)

if __name__ == "__main__":
    Z = {s:zeta(s) for s in (2,3,5,7,9)}
    check([(5,),(2,3)], 10**68)
    check([(3,3),(2,2,2)], 10**68)
    check([(7,),(2,5),(2,2,3)], 10**44)
    check([(9,),(2,7),(2,2,5),(2,2,2,3),(3,3,3)], 10**25)
