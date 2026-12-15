"""Green 12. Integer lower bounds and an independent search on small groups."""
from itertools import product
from collections import Counter
from math import prod
from fractions import Fraction as F

def q(m):
    return 15*m*m - 14*m

def f(m,r):
    return 2*(m*m*r**3 + m*r**4 + r**5) - 3*q(r) - 4*r*(m-r)

def two(m,rs):
    return 2*m**5 - q(m) + 5*sum(f(m,r) for r in rs)

def extra(m,n):
    if m<10: return F(0)
    u = max(F(1),F(m*(m-1),n-1))
    return 5*m*(m-1)*(m-2)*(u**4+(m-5)*u**2+13-m-9*u)

def base(m,n):
    if n==1: return m
    r,k=divmod(m*(m-1),n-1)
    return two(m,[r]*(n-1-k)+[r+1]*k)

def covers(m,n,third=True):
    return n**6*(base(m,n)+(extra(m,n) if third else 0))>=m**15

def first_gap(third):
    for n in range(1,151):
        for m in range(0,(n+3)//4):
            if not covers(m,n,third):return (n,m)

def crosscheck(shape):
    G=list(product(*[range(i) for i in shape]))
    n=len(G)
    table=[[G.index(tuple((x+y)%k for x,y,k in zip(a,b,shape))) for b in G] for a in G]
    tested=0
    for bitmask in range(1<<n):
        m=bitmask.bit_count()
        neigh=[{j for j in range(n) if (bitmask>>row[j])&1} for row in table]
        r=[len(neigh[0]&nbor) for nbor in neigh]
        assert sum(r)==m*m
        # Translate x[0] to zero and add its original value to every y.
        # Enumerate just the restricted patterns. Count the admissible y labels.
        B=C=Q=0
        for tail in product(range(n),repeat=4):
            x=(0,)+tail
            counts=Counter(x)
            binary=len(counts)<=2
            triple=len(counts)==3 and max(counts.values())==3
            if not binary and not triple:continue
            cols=[neigh[x[i]]&neigh[x[i-1]]&neigh[x[i-2]] for i in range(5)]
            total=prod(map(len,cols))
            if not total:continue
            small=sum(len(set(y))<=2 for y in product(*cols))
            if binary:
                B+=total
                C+=small
            else:
                Q+=total-small
        assert B==m**5+5*sum(m*m*t**3+m*t**4+t**5 for t in r[1:])
        assert 2*B-C==two(m,r[1:])>=base(m,n)
        actual=0
        for h,k in product(range(1,n),repeat=2):
            if h==k: continue
            a,b=r[h],r[k]
            s=len(neigh[0]&neigh[h]&neigh[k])
            actual+=5*s*(m*s*a*b-10*s+14-2*(a+b)-m)
            actual+=5*s*((a*b)**2+14-9*s-3*(a+b))
        assert actual==Q>=extra(m,n)
        tested+=1
    return tested

def check_bonus(A,n):
    """Reconstruct triple intersections from ordered triples of points."""
    m=len(A)
    r=Counter((y-x)%n for x in A for y in A if x!=y)
    pairs=Counter(((y-x)%n,(z-x)%n) for x in A for y in A for z in A
                  if x!=y and y!=z and x!=z)
    assert sum(pairs.values())==m*(m-1)*(m-2)
    adjacent=separated=0
    for (h,k),s in pairs.items():
        a,b=r[h],r[k]
        # A fixed shared column pins the first label.
        bad_adj=s*(1+15*(s-1)+3*(a+b-2*s)+(m-a-b+s))
        bad_sep=s*(1+15*(s-1)+3*(a+b-2*s))
        adjacent+=s*s*m*a*b-bad_adj
        separated+=s*a*a*b*b-bad_sep
    assert 5*(adjacent+separated)>=extra(m,n)
    assert two(m,[r[h] for h in range(1,n)])>=base(m,n)

def main():
    assert first_gap(False)==(65,16)
    assert first_gap(True)==(73,18)
    print("First sparse gap using two labels",first_gap(False))
    print("First sparse gap including three labels",first_gap(True))
    print("For (N,m)=(65,16) the scaled lower bound T/N is",base(16,65)+extra(16,65))
    print("Sparse sizes certified, with empty sets",sum((n+3)//4 for n in range(1,73)))
    # All abelian groups of orders 1 to 5; also the cyclic group of order 6.
    tested=sum(crosscheck(shape) for shape in [(1,),(2,),(3,),(4,),(2,2),(5,),(6,)])
    print("Subsets checked directly",tested)
    # A much larger orbit test via translation intersection counts.
    A={7,11,19,25,32,34,39,46,58,72,82,83,84,86,88,93,103,113,114,125,144,146,154,163,
       164,166,167,179,187,190,209,214,216,217,234,256,257}
    m,n=len(A),271
    rs=[sum((x+h)%n in A for x in A) for h in range(1,n)]
    assert n**6*(2*m**5-m)<m**15<=n**6*two(m,rs)
    check_bonus(A,n)
    for n,m in [(10,10),(40,10),(65,16),(72,17),(73,18),(157,25)]:
        check_bonus(set(range(m)),n)
        check_bonus(set(sorted(range(n),key=lambda j:(j*j+7*j+3)%n)[:m]),n)
    print("Larger triple-intersection checks",13)
    print("271 example, lower bound from two labels",two(len(A),rs))

if __name__=="__main__":
    assert __debug__
    main()
