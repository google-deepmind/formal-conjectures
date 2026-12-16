"""ID 376. Exact arithmetic checks of a disk argument. No numerical zeta zeros."""
from fractions import Fraction as Q
from math import ceil

R, r, h = Q(31,16), Q(27,16), Q(3,4)
assert 2-R == Q(1,16)
assert Q(3,2)**2 + h*h < r*r < R*R
assert 1-r/R == Q(4,31) > Q(1,8)
assert 1-Q(1,4)-Q(1,2) == Q(1,4)
assert 8*17*4*(1+(h+4)/2) == 1836 < Q(8,3)**8

# Simulate a divisor with multiplicity two at the left endpoint and
# multiplicity three at the right endpoint of each ordinate. The right
# endpoint is synthetic and deliberately violates the zeta zero-free line.
def test(T):
    m = ceil(2*T/3)
    assert m <= T
    covered = 0
    for j in range(m):
        k = (2*j+1)*h
        assert k <= T+h and 8*17*(k+4)**2 <= 1836*T*(1+k)
        a,b = k-h,min(T,k+h)
        assert a < b
        for x,mult in [(Q(1,2),2),(Q(1),3)]:
            for y in [a,b]:
                assert (2-x)**2+(y-k)**2 < r*r
            # Partition strip into (a,b], not [a,b].
            covered += (int(8*b)-int(8*a))*mult
    assert covered == 5*int(8*T)

for t in range(16, 8*64+1):
    test(Q(t,8))

# Unit boundary identity for the disk factors at rational circle points.
checks = 0
for i in range(-12,13):
    for j in range(-12,13):
        a,b = Q(i,8),Q(j,8)
        if not 0 < a*a+b*b <= r*r:
            continue
        for k in range(-8,9):
            u = Q(k,4)
            x,y = R*(1-u*u)/(1+u*u), R*2*u/(1+u*u)
            assert x*x+y*y == R*R
            assert R*R*((x-a)**2+(y-b)**2) == (R*R-a*x-b*y)**2+(b*x-a*y)**2
            checks += 1
print('heights', 8*64-16+1, 'factor checks', checks, 'constant at epsilon=1/10', 8*(8+10))
