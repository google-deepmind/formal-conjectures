"""ID 229. Exact optimizations in the weighted cutoff argument."""
from fractions import Fraction as Q
from itertools import product
for j in range(1,13):
    # Deliberately produce a different best-fit slope at each scale.
    w = (1, 2, 3)
    v = (j, 2*j+1, 3*j-1)
    dot = sum(x*y for x,y in zip(w,v))
    m = sum(x*x for x in w)
    slope = Q(dot,m)
    residual = sum((x-slope*y)**2 for x,y in zip(v,w))
    assert residual == Q(27,14)
    for offset in range(-4,5):
        assert sum((x-(slope+offset)*y)**2 for x,y in zip(v,w)) == residual + offset**2*m
for power in (0,1,2):
    weights = [Q(j**power) for j in range(1,65)]
    capacity = 1/sum(1/t for t in weights)
    jumps = [capacity/t for t in weights]
    assert sum(jumps)==1 and sum(t*x*x for t,x in zip(weights,jumps))==capacity
    assert capacity <= sum(weights)/64**2
    print('229 power, 64-shell minimum',power,capacity)
checked = 0
for weights in product(range(1,5),repeat=3):
    cap = 1/sum(Q(1,t) for t in weights)
    for a in range(13):
        for b in range(13-a):
            assert sum(t*x*x for t,x in zip(weights,(a,b,12-a-b))) >= 144*cap
            checked += 1
print('229 discrete competitors',checked)
