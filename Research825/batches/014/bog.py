"""Exact checks for the tenfold binary sumset in row 075. No dependencies."""
from itertools import combinations_with_replacement
from math import comb

# At q=a/b bound the root from above and the reciprocal constant from below.
a,b=986,10**6
assert (2*b-2*a)**20030 > 2**20000 * b**20030
assert 1024*a*(b-a)**9 > b**10
n,r=10**6,1000
ell=comb(n,r).bit_length()-1
assert 5000*(n-10*r)>5007*(n-ell)
print("075 ball n, r, log-size floor lower bound, numerator surplus",n,r,ell,5000*(n-10*r)-5007*(n-ell))

# Probabilities r_i = h_i/8. Select h_i of 4 slots in a consecutive
# cyclic run and hand the next position to i+1. A selected bit is fair.
checked=0
for h in combinations_with_replacement(range(5),10):
    slots=[[] for _ in range(4)]
    pos=0
    for i,k in enumerate(h):
        for j in range(k):
            slots[(pos+j)%4].append(i)
        pos+=k
    assert max(map(len,slots))-min(map(len,slots))<=1
    for target in range(2):
        fail=0
        hits=[0]*10
        # Use a parity-constrained uniform law for at least two fair bits.
        total=0
        for slot in slots:
            m=len(slot)
            assert len(set(slot))==m
            legal=[x for x in range(1<<m) if m<2 or x.bit_count()%2==target]
            weight=512//len(legal)
            for x in legal:
                total+=weight
                fail+=weight*(x.bit_count()%2!=target)
                for j,i in enumerate(slot):
                    hits[i]+=weight*((x>>j)&1)
        assert total==2048 and hits==[256*k for k in h]
        assert fail<=256*max(8-sum(h),0)
        checked+=1
print("075 conditional parity tests",checked)

def downsets(n):
    if n==0:
        yield frozenset()
        yield frozenset([0])
        return
    small=list(downsets(n-1))
    for lo in small:
        for hi in small:
            if hi<=lo:
                yield lo|{x+(1<<(n-1)) for x in hi}

# Literal tenfold XOR for the translated radius-one ball.
for n in [11,12,15]:
    A=[0]+[1<<i for i in range(n)]
    s={0}
    for _ in range(10):
        s={x^y for x in s for y in A}
    assert s=={x for x in range(1<<n) if x.bit_count()<=10}
    print("075 radius-one ball n, tenfold size, maximal affine dimension",n,len(s),10)

count=0
for A in downsets(5):
    if not A:
        continue
    s={0}
    for _ in range(10):
        s={x^y for x in s for y in A}
    k=max(x.bit_count() for x in s)
    assert all((x&y) in s for x in s for y in range(32))
    assert 2**(5-k)*len(A)<=32
    count+=1
assert count==7580
print("075 nonempty downsets, dimension five",count)
