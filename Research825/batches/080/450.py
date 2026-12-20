"""ID 450. Exact local factors and near misses. Python 3.8+."""
from math import gcd, isqrt
S = (2, 3, 5, 7)

def part(n, p):
    assert n > 0
    f = 1
    while n % p == 0:
        n //= p
        f *= p
    return f

def data(d, t, y):
    x = d*t*t
    g = gcd(y, t**3)
    u, v = y//g, t**3//g
    delta = abs(u*u - d**3*v*v)
    D = abs(y*y - x**3)
    assert delta*g*g == D > 0 and gcd(u, v) == 1
    W = P = g*g
    direct = g*g
    for p in S:
        uv, loss = part(u*v, p), part(delta, p)
        P *= uv
        W *= max(uv, loss)
        direct //= part(g, p)**2
        direct *= max(part(y*t**3,p), part(D,p))
        if d%p:
            assert min(uv, loss) == 1
    assert direct == W
    return D, W, P

ds = [d for d in range(2,81) if all(d % (i*i) for i in range(2,isqrt(d)+1))]
total = hits = extra = misses = 0
bad = []
for d in ds:
    for t in range(1,1501):
        x = d*t*t
        y0 = isqrt(x**3)
        for y in (y0, y0+1):
            D,W,P = data(d,t,y)
            total += 1
            hits += W*W >= x
            extra += P*P < x <= W*W
            if D*D < x:
                misses += 1
                if W*W >= x:
                    bad.append((d,t,y,D,W))
print('450 kernels, pairs, covered, extra, D^2 < x',len(ds),total,hits,extra,misses)
print('450 covered with D^2 < x',len(bad),bad[:4])
