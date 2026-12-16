"""233. Three lattice layers in six dimensions, counted via symmetric polynomials."""
from math import comb
from itertools import product
for n in (1,2,3,7,10):
    # L1 ball. Exactly j nonzero entries can be signed and placed independently.
    def ball(d):
        return sum(2**j*comb(d,j)*comb(n,j) for j in range(min(n,d)+1))
    # Three parallel slices inside the ball.
    slice_count = ball(5)+2*sum(2**j*comb(5,j)*comb(n-1,j) for j in range(min(5,n-1)+1))
    if n<=3:
        pts=[x for x in product(range(-n,n+1),repeat=6) if sum(map(abs,x))<=n]
        assert len(pts)==ball(6)
        assert sum(abs(x[0])<=1 for x in pts)==slice_count
    assert slice_count<=3*ball(5)
    print('233 radius, flat slice, tube, full ball',n,ball(5),slice_count,ball(6))
