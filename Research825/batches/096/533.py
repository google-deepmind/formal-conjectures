"""Primitive square offsets. Restricted divisors versus independent trial division."""
from math import gcd, isqrt
miss = []
maximum = (0,0)
for x in range(2,5001):
    for t in range(1, isqrt(x-1)+1):
        if (x+t)%2 == 0 or gcd(x,t)>1:
            continue
        n=x*x+t*t
        test=all(n%d for d in range(5,x+1,4))
        assert test == all(n%d for d in range(2,isqrt(n)+1))
        if test:
            maximum=max(maximum,(t,x))
            assert x*x < n < x*(x+1)
            break
    else:
        miss.append(x)
        assert any(all((x*x+a)%d for d in range(2,x+1)) for a in range(1,x))
print("533 misses, first ten, last, maximal (least t,x)",len(miss),miss[:10],miss[-1],maximum)
