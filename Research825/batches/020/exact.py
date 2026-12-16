"""ID 104. Exact column-direction counts and explicit 3-dimensional certificates."""
from collections import Counter
from itertools import combinations, product
from math import gcd, factorial, comb

witnesses={
3:"021 211 201 112 010 100 220 121 000 012 222 102",
4:"200 201 010 023 321 012 313 333 120 332 102 213 132 220 101 031",
5:"020 202 013 311 001 330 401 124 422 123 314 234 432 210 141 143 302 244 433 040",
6:"032 340 444 405 213 244 110 542 325 134 521 131 201 150 503 421 015 033 555 324 353 412 002 250",
}

def nonflat(rows):
    # Five rows in dimension 3. Test for a nonzero affine minor at row zero.
    x,y,z=rows[0]
    D=[(a-x,b-y,c-z) for a,b,c in rows[1:]]
    return any(a*(e*i-f*h)+b*(f*g-d*i)+c*(d*h-e*g)
               for (a,b,c),(d,e,f),(g,h,i) in combinations(D,3))

def weights(n):
    w=Counter()
    for col in product(range(n),repeat=5):
        d=tuple(c-col[0] for c in col)
        if any(d):
            h=gcd(*d)
            if next(c for c in d if c)<0:
                h=-h
            w[tuple(c//h for c in d)]+=1
    assert sum(w.values())+n==n**5
    return w

def labelled5(n):
    # m=5,d=3. Valid supports of at most three directions have size exactly three.
    w=weights(n)
    total=0
    for a,b,c in combinations(w,3):
        rows=list(zip(a,b,c))
        if len(set(rows))==5 and nonflat(rows):
            total+=6*w[a]*w[b]*w[c]
    return total

if __name__=="__main__":
    for n,code in witnesses.items():
        pts=[tuple(map(int,t)) for t in code.split()]
        assert len(set(pts))==len(pts)==4*n
        assert all(len(a)==3 and min(a)>=0 and max(a)<n for a in pts)
        assert all(nonflat(S) for S in combinations(pts,5))
        print("104 d=3, N, optimum, five-sets",n,len(pts),comb(len(pts),5))
    for n in (2,3):
        direct=sum(nonflat(S) for S in combinations(product(range(n),repeat=3),5))
        assert labelled5(n)==factorial(5)*direct
        print("104 d=3, N, admissible five-sets",n,direct)
