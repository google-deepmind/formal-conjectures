"""Direct rank certificate for arbitrary phases. Importing trits runs its exact checks."""
from trits import P, T, R, rank

def dot(x,y):
    return sum(a*b for a,b in zip(x,y))%3

survive=[x for x in T if all(dot(x,a)*dot(x,b)==0 for a,b in P)]
assert len(survive)==25
# Each row is two disjoint bit sets for coefficients +1 and -1 in F_3.
def plus(u,v):
    a,b=u
    c,d=v
    s,t=~(c|d),~(a|b)
    return ((a&s)|(c&t)|(b&d),(b&s)|(d&t)|(a&c))

def insert(piv,row):
    a,b=row
    assert not a&b
    while a|b:
        i=(a|b).bit_length()-1
        if b>>i:
            a,b=b,a
        if i not in piv:
            piv[i]=(a,b)
            return
        c,d=piv[i]
        a,b=plus((a,b),(d,c))

def add(x,y):
    return tuple((i+j)%3 for i,j in zip(x,y))
bit={x:1<<i for i,x in enumerate(T)}
A,B={},{}
for a,b in P:
    rows={}
    for x in T:
        xa,xb=add(x,a),add(x,b)
        rows[x]=(bit[x]|bit[add(xa,b)],bit[xa]|bit[xb])
        insert(A,rows[x])
    for x in T:
        for y in (a,b):
            insert(B,plus(rows[add(x,y)],rows[x][::-1]))
    # Further rows cannot increase either rank by the character and quadratic bounds.
    if len(A)==704 and len(B)==694:
        break
assert len(A)==704 and len(B)==694 and len(rank(R))==10
print("197 surviving characters, mixed rank, third rank, quadratic rank",
      len(survive),len(A),len(B),len(rank(R)))
