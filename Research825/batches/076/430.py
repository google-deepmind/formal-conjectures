"""ID 430: exact power comparisons or positive-term log lower bounds."""
from math import isqrt

stop = 2_000_000
mask = bytearray([1])*(stop+1)
mask[0:2] = bytes(2)
for d in range(2, isqrt(stop)+1):
    if mask[d]:
        mask[d*d::d] = bytes(1+(stop-d*d)//d)
primes = [j for j in range(stop+1) if mask[j]]
special = []
best = None
for k, (p, r) in enumerate(zip(primes,primes[1:]),1):
    # log 2 > 2/3 + 2/81, log y >= 2(y-1)/(y+1), y=p/2^a
    a = p.bit_length()-1
    t = 2**a
    left = p*(56*a*(p+t) + 162*(p-t))
    right = k*(r-p)*81*(p+t)
    if left <= right:
        special.append((k,p,r))
        assert r**k < p**(k+1)
    if k <= 128:
        assert r**k < p**(k+1)
    if p >= 1000 and (best is None or left*best[1] < right*best[0]):
        best = left,right,k,p,r
print("430: pairs",len(primes)-1,"last",primes[-2:],"needed direct powers",special)
print("430: smallest rational certificate ratio for p>=1000, numerator/denominator/k/p/r",best)
