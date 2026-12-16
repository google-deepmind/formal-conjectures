"""ID 312. Exact star discrepancy threshold for sqrt(2) in moving bases."""
from bisect import insort
from math import isqrt


def last_bad(b):
    # The truncation certifies order and resolves easy comparisons. All threshold tests are exact.
    scale = 1 << 64
    power = 1
    orbit = []
    bad = 0
    for n in range(1,129):
        power *= b
        square = 2*power*power
        whole = isqrt(square)
        key = isqrt(square*scale*scale) - whole*scale
        insort(orbit,(key,square,whole))
        if n<32:
            continue
        assert all(u[0]<v[0] for u,v in zip(orbit,orbit[1:]))
        # Require (i/n - 1/5) <= y_i <= ((i-1)/n + 1/5).
        for i,(k,a,m) in enumerate(orbit,1):
            if (5*i-n)*scale <= 5*n*k and 5*n*(k+1) <= (5*i+n-5)*scale:
                continue
            # sqrt(a) is irrational. Compare to rationals by squaring.
            lo = 5*n*m+5*i-n
            hi = lo+2*n-5
            if not lo*lo < 25*n*n*a < hi*hi:
                bad = n
                break
    return bad


for start in (128,1024,10**6):
    vals = [last_bad(b) for b in range(start+1,start+129)]
    print('312 start',start,'passes among 128 for M=32,64,96,128',
          [sum(u<M for u in vals) for M in (32,64,96,128)])
