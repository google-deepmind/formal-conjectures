"""ID 040. Exact checks for a cyclic gap lemma and the Singer cutting route."""
from fractions import Fraction as Q
from math import gcd


def constants():
    # m = 10. Bounds valid for pi < 22/7 and k >= K.
    K, delta = 3_000_000, Q(1,500_000)
    eta = delta + Q(3, 2*K)
    assert eta == Q(1,400000) < Q(1,630)**2
    a = sum((19-2*h)*h for h in range(1,10))
    b = sum((19-2*h)*(8*h*(h-1)+2*h) for h in range(1,10))
    assert (a,b) == (285,9210)
    cost = 2*Q(66,7)*(a*Q(1,630)+b*eta+Q(a,2*K))
    margin = 90*Q(7,33)-10-cost
    assert margin > Q(1,10)
    print("Sidon Fourier margin >", margin)


def difference_set(p):
    # Try t modulo t^3 + a*t + b. Check the actual difference property below,
    # so the finite evidence is independent of the existence theorem.
    v = p*p+p+1
    for a in range(p):
        for b in range(1,p):
            if any((x**3+a*x+b)%p == 0 for x in range(p)):
                continue
            x,y,z = 1,0,0
            points = []
            for i in range(v):
                if z == 0:
                    points.append(i)
                x,y,z = -b*z%p, (x-a*z)%p, y
                if y==z==0:
                    break
            if i+1 == v and y==z==0 and x:
                assert len(points)==p+1
                assert len({(i-j)%v for i in points for j in points if i!=j}) == v-1
                return points, a, b
    raise ValueError(p)


def example(p):
    D,a,b = difference_set(p)
    v = p*p+p+1
    best, worst = 0,v
    for u in range(1,v//2+1):  # minus a unit reflects all gaps
        if gcd(v,u)!=1:
            continue
        B = sorted(u*x%v for x in D)
        gaps = [y-x for x,y in zip(B,B[1:]+[v])]
        assert len(set(gaps))==p+1 and sum(gaps)==v
        G = max(gaps)
        worst = min(worst,G)
        if G>best:
            best=G
            multiplier=u
            start=B[(gaps.index(G)+1)%len(B)]
    A = sorted(1+(multiplier*x-start)%v for x in D)
    N = v-best+1
    assert min(A)==1 and max(A)==N
    assert len({x+y for x in A for y in A if x<=y})==(p+1)*(p+2)//2
    if p == 251:
        from pathlib import Path
        assert A == list(map(int,Path(__file__).with_name("marks252.txt").read_text().split()))
        assert len({(i-j)%v for i in A for j in A if i != j}) == 63252
    t = max(i for i in range(p+2) if (p+1-i)**2 >= N)
    print("Sidon p, a, b, minG, maxG, u, start, N, floor excess", p,a,b,worst,best,multiplier,start,N,t)


if __name__=="__main__":
    constants()
    for p in (5,11,17,31,43,61,83,101,251):
        example(p)
