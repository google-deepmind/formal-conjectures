"""Checked squarefree multiplication, using missing supports as row labels."""
from itertools import combinations, product
from math import comb

def subsets(A,s):
    return [frozenset(x) for x in combinations(sorted(A),s)]

def raw(n,d,k,t):
    # Group subsets in the Lean definition by counts of the two degrees.
    return sum((-1)**(a+b)*comb(n,a)*comb(k,b)*comb(n+t-2*a-d*b-1,n-1)
               for b in range(min(k,t//d)+1)
               for a in range(min(n,(t-d*b)//2)+1))

def supports(V,forms,j):
    return [[B-T for B in F if T<=B] for F in forms for T in subsets(V,j)]

def independent(cols):
    # Disjoint nonempty supports give a full unimodular column minor.
    assert all(cols)
    entries = [r for col in cols for r in col]
    assert len(set(entries)) == len(entries)

def onto(V,cols,size):
    # Every target row occurs individually as a unit column.
    assert {col[0] for col in cols if len(col)==1} == set(subsets(V,size))

def audit(n,d,k,actual):
    assert actual[-1]==0 and all(x>0 for x in actual[:-1])
    assert [raw(n,d,k,t) for t in range(len(actual)-1)] == actual[:-1]
    assert raw(n,d,k,len(actual)-1) <= 0

def steiner(n,s,blocks):
    V = range(n)
    d = n-2*s
    assert all(len(B)==2*s and B<=set(V) for B in blocks)
    assert sorted([tuple(sorted(T)) for B in blocks for T in subsets(B,s)]) == list(combinations(V,s))
    actual = [comb(n,t) for t in range(d)]
    for j in range(s+1):
        cols = supports(V,[blocks],j)
        independent(cols)
        actual.append(comb(n,d+j)-len(cols))
    onto(V,cols,s)
    audit(n,d,1,actual)
    print("433 n,s,blocks,permutation size,first zero:",n,s,len(blocks),len(cols),len(actual)-1)

def plane():
    P = [v for v in product(range(3),repeat=3) if next((x for x in v if x),0)==1]
    assert len(P)==13
    return [frozenset(i for i,v in enumerate(P) if sum(a*b for a,b in zip(u,v))%3==0)
            for u in P]

def hexads():
    # A finite recipe. No code or design classification is assumed.
    g = sum(1<<j for j in (11,9,7,6,5,1,0))
    out = []
    for msg in range(4096):
        w = 0
        for bit in range(12):
            if msg>>bit & 1:
                w ^= g << bit
        if w.bit_count()==7 and w>>22:
            out.append(frozenset(i for i in range(22) if w>>i & 1))
    return out

def affine(m):
    P = list(product(range(3),repeat=m))
    V = range(len(P))
    n = len(P)
    def line(x,u):
        return frozenset(P.index(tuple((a+t*b)%3 for a,b in zip(x,u))) for t in range(3))
    classes = [set(line(x,u) for x in P) for u in P if next((a for a in u if a),0)==1]
    assert len(classes)==(n-1)//2
    for C in classes:
        assert all(len(B)==3 for B in C) and 3*len(C)==n and set().union(*C)==set(V)
    # Complete the disjoint-sum forms to a basis by omitting one pivot per class.
    allblocks = subsets(V,3)
    pivots = [min(C,key=lambda B:sorted(B)) for C in classes]
    assert len(set(pivots))==len(classes)
    independent(supports(V,classes,0))
    extra = [B for B in allblocks if B not in pivots]
    assert len(extra)+len(classes)==comb(n,3)
    onto(V,supports(V,classes[:1],2),1)
    d = n-3
    for k in [*range(1,len(classes)+2),len(allblocks)-1,len(allblocks),len(allblocks)+1]:
        cols = supports(V,classes[:k],1)
        independent(cols)
        if k>=len(classes):
            onto(V,cols,2)
        actual = [comb(n,t) for t in range(d)]
        actual.append(max(0,len(allblocks)-k))
        if actual[-1]:
            actual.append(comb(n,2)-len(cols))
        if actual[-1]:
            actual.append(0)
        audit(n,d,k,actual)
    print("434 n,classes,basis size,profiles:",n,len(classes),len(allblocks),len(classes)+4)

if __name__=="__main__":
    steiner(13,2,plane())
    steiner(22,3,hexads())
    affine(2)
    affine(3)
