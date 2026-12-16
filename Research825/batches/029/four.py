"""ID 192. Integer and rational tests of AME(8,4) support obstructions."""
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, prod


def polynomial_check():
    weights=[comb(8,h)*3**(8-h) for h in range(9)]
    bounds=[]
    for roots in combinations(range(8),4):
        den=prod(8-i for i in roots)
        q=[F(prod(j-i for i in roots),den) for j in range(9)]
        if min(q)>=0:
            bounds.append((sum(x*y for x,y in zip(weights,q))/4**8,roots))
    print("192 quartic optimum over four distinct grid roots",min(bounds))
    assert min(bounds)==(F(7,2560),(0,1,3,4))


def shells(a,b,c):
    out=[1,a,b,c]
    for j in range(4,9):
        out.append(comb(8,j)*2*4**(j-4)-sum(comb(8-i,8-j)*v for i,v in enumerate(out)))
    return out


def packing(n):
    edges=list(combinations(range(n),2))
    ts=[sum(1<<edges.index(e) for e in combinations(t,2))
        for t in combinations(range(n),3)]
    def extend(start,seen):
        return max([0]+[1+extend(i+1,seen|ts[i]) for i in range(start,len(ts))
                        if not seen&ts[i]])
    return extend(0,0)


def trade():
    assert shells(1,0,0)[6]==-14
    assert shells(0,1,0)[6]==67
    assert shells(0,0,1)[6]==102
    caps=[packing(n) for n in (5,6,8)]
    assert caps==[2,4,8]
    print("192 triple packing numbers",caps)
    families=[(j,k) for j,k in product(range(16),range(5)) if j+3*k==15]
    assert min(2*j+3*k for j,k in families)==18>10+5
    print("192 possible counts of double and triple agreements",families)
    for k in range(2,9):
        a=shells(0,0,k)
        assert sum(a)==512 and min(a)>=0
    print("192 distance shells at eight triples",shells(0,0,8))


def degree_three():
    pairs=list(combinations(range(3),2))
    # Sorted column degrees before removing the distinguished row.
    for target in ((2,2,2),(2,2,3)):
        valid=[]
        for m in range(1,4):
            for rows in product(pairs,repeat=m):
                if tuple(sorted(1+sum(j in r for r in rows) for j in range(3)))!=target:
                    continue
                if all(len(set(a)&set(b))!=1 for a,b in combinations(rows,2)):
                    valid.append(rows)
        assert not valid
    print("192 no local support for one exceptional row")


if __name__=="__main__":
    polynomial_check()
    trade()
    degree_three()
