"""058. Exact cut inequalities for binary syndrome maps. No floating point."""
from fractions import Fraction
from itertools import combinations_with_replacement, product
from math import comb, factorial

def images(columns):
    rows = [{0}]
    for c in columns:
        rows.append(set())
        for i in range(len(rows)-1,0,-1):
            rows[i].update(x ^ c for x in rows[i-1])
    return rows, len(set.union(*rows))

def audit():
    # Two columns per class, with repetition and zero allowed.
    pairs = [images(cols) for cols in combinations_with_replacement(range(8),2)]
    checks = strict = 0
    for (L,u),(R,v),(Z,w) in product(pairs,repeat=3):
        reached = set()
        upper = 0
        for radius in range(4):
            for i,j in product(range(3),repeat=2):
                k = radius-i-j
                if k not in range(3):
                    continue
                new = {x ^ y ^ z for x in L[i] for y in R[j] for z in Z[k]}
                cap = min(comb(2,i),u)*min(comb(2,j),v)*min(comb(2,k),w)
                assert len(new)<=cap
                reached.update(new)
                upper+=cap
            assert len(reached)<=upper
            checks+=1
            strict += upper<sum(comb(6,i) for i in range(radius+1))
    print("058 cut tests, stricter counts",checks,strict)

def mass(r,a,b,z,den):
    # L,R each have mass (den-z)/(2 den), Z has mass z/den.
    return Fraction(sum(comb(r,i)*comb(r-i,j)*(den-z)**(i+j)*(2*z)**(r-i-j)
                        for i in range(a+1) for j in range(min(r-i,b)+1)),(2*den)**r)

if __name__=="__main__":
    assert __debug__
    audit()
    for r in [4,16,64,256]:
        central=mass(r,r//2,r//2,0,1)
        assert central==Fraction(comb(r,r//2),2**r)
        print("058 r, disjoint balanced density floor",r,1/central)
        # Least excess rank coefficient for density <= 2 at equal cut, no deletion.
        counts=[comb(r,i) for i in range(r+1)]
        least=next(h for h in range(r+1) if
                   2*sum(sorted(counts,reverse=True)[:h+1])>=2**r)
        print("058 minimum overlap units required for D <= 2",least)
        for z in [1,2]:
            assert mass(r,r//2,r//2,z,r)>central
    c=Fraction(818**3,2**26)
    for t in (1,2,3,4):
        print("058 direct sum upper, radius",3*t,(c*t**3)**t/factorial(3*t))
