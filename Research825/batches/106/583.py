"""Half-walk intersections using exact bit sets. Python 3.10+."""
from fractions import Fraction

def pairs(d,n):
    steps = [s*(2*n+1)**i for i in range(d) for s in (-1,1)]
    paths = []
    def visit(path):
        if len(path)==n+1:
            paths.append(path[1:])
            return
        for step in steps:
            y=path[-1]+step
            if y not in path:
                visit(path+(y,))
    visit((0,))
    seen={}
    for i,p in enumerate(paths):
        bit=1<<i
        for x in p:
            seen[x]=seen.get(x,0)|bit
    # By symmetry, fix only the first step of the first arm.
    total=0
    for p in paths:
        if p[0]!=1: continue
        bad=0
        for x in p:
            bad |= seen[x]
        total += len(paths)-bad.bit_count()
    return len(paths),2*d*total

for d,m in [(1,5),(2,5),(3,3)]:
    c={}
    for n in range(1,2*m+1):
        a,b=pairs(d,n)
        assert c.setdefault(n,a)==a and b<=a*a
        c[2*n]=b
    assert c[1]==2*d and c[2]==2*d*(2*d-1)
    def p(n):
        return Fraction(c[2*n],c[n]**2)
    print('583 d, length, count, join probability',d,4*m,c[4*m],p(2*m))
    r=[p(n)/p(2*n) for n in range(1,m+1)]
    print('583 d, consecutive doubling ratios',d,*r)
    if d==1: assert set(r)=={1}
    if d==2: print('583 signs vs 2^(11/32)',*[1 if x**32>2**11 else -1 if x**32<2**11 else 0 for x in r])
