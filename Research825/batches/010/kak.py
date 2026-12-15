"""Exact observation-time certificates for Green 37, local 053. Run without -O."""
from fractions import Fraction as F
from itertools import product

# Each layer is (join, pivot, weight, paired observations).
certs = {
    5: (F(7,4), [(0,1,F(2,3),{2:3,4:2})]),
    7: (F(19,11), [(0,6,F(-1,2),{2:1,3:2,4:4})]),
    10: (F(12,7), [(0,8,F(-1,3),{2:1,4:3,5:5,6:9}),
                   (2,4,F(1),{5:5,6:4})]),
    14: (F(65,38), [(3,6,F(1,4),{0:5,2:4,4:1,8:13,9:11,10:10,12:9}),
                    (0,4,F(1,6),{8:12,10:10,12:9})]),
    25: (F(41,24), [(4,12,F(1,3),{0:5,6:3,8:1,14:19,15:15,16:13,18:11,20:10,24:9}),
                    (20,16,F(-1,4),{0:15,8:14,14:8,15:0,18:24,24:18}),
                    (0,8,F(1,10),{18:18,24:15})]),
}

def check(R, layers):
    if not layers:
        if len(R) == 2:
            return F(2)
        a,b,c = sorted(R)
        assert a+c == 2*b
        return F(11,6)
    u,b,w,pairs = layers[0]
    assert w and b != u and {u,b} <= R
    for t,s in pairs.items():
        assert t in R-{u,b} and s in R-{u}
        A,B = w*(b-u)/(t-u), F(1,s-u)
        assert A and B
        assert (A+B,A*(t-u),B*(s-u)) == (w,w*(b-u),1)
    return 2-1/(2*check(set(pairs),layers[1:]))

for k,(expected,layers) in certs.items():
    beta = check(set(range(k)),layers)
    assert beta == expected
    # Search for a failure on every six-line system of these slopes and starts.
    count = 0
    for starts in product(range(4),repeat=6):
        M = max(len({x+t*d for d,x in enumerate(starts,1)}) for t in range(k))
        assert 6**beta.denominator <= M**beta.numerator
        count += 1
    print('053 k >=',k,'lower power',1/beta,'finite smoke tests',count)

# Extend a sparse certificate by one layer without allocating the ambient interval.
for old,u,b,m,k,beta in [(14,14,7,60,841,F(111,65)),
                         (25,2,-2,3063060,5654881,F(70,41))]:
    layers=certs[old][1]
    T=set()
    for x,y,w,pairs in layers:
        T.update([x,y,*pairs,*pairs.values()])
    assert u not in T and b not in T
    new={t:u+F(m*(t-u),t-b) for t in T}
    assert all(v.denominator==1 for v in new.values())
    R={*T,u,b,*new.values()}
    assert max(R)-min(R)+1==k
    assert check(R,[(u,b,F(1,m),new)]+layers)==beta
    print('053 extended length, lower power, time count',k,1/beta,len(R))

# A smaller three-layer certificate with a three-term base.
layers49=[
 (15,24,F(1,8),{0:20,6:19,12:17,16:14,18:11,20:5,27:47,28:41,30:35,32:32,33:31,36:29,42:27,48:26}),
 (48,36,F(-1,12),{0:32,12:30,18:28,20:27,27:20,28:18,30:12,32:0}),
 (27,32,F(-1,12),{12:18,20:20,28:30})]
assert check(set(range(49)),layers49)==F(111,65)
print('053 shorter three-layer certificate',49,F(65,111))
