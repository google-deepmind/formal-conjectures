"""Finite two-sided sieve certificate for local 071. No logarithms or floating point."""
from math import gcd
from collections import Counter
from itertools import accumulate

def primes(n):
    flags = bytearray([1])*(n+1)
    for i in range(2,n+1):
        if flags[i]:
            yield i
            flags[i*i::i] = bytes(len(range(i*i, n+1, i)))

def bounds(W):
    arr = [int(gcd(i,W)==1) for i in range(W)]
    pref = list(accumulate(arr+arr, initial=0))
    def extrema(h):
        q, r = divmod(h,W)
        vals = [pref[j+r]-pref[j] for j in range(W)]
        base = q*pref[W]
        return base+min(vals), base+max(vals)
    return extrema

def evaluate(n,ps,z,W,extrema):
    minimum = extrema(n)[0]
    assert minimum > 0
    lengths = Counter((n+p-1)//p for p in ps if z<p<=n)
    capacity = sum(num*extrema(h)[1] for h,num in lengths.items())
    if n==100 and W<=210:
        # Directly enumerate all common offsets and all individual tail classes.
        least = n
        for b in range(W):
            left = [j for j in range(1,n+1) if gcd(j-b,W)==1]
            least = min(least,len(left))
            cap = sum(max(Counter(x%p for x in left).values()) for p in ps if z<p<=n)
            assert cap <= capacity
        assert least == minimum
    return capacity//minimum, z, minimum, capacity

def main():
    ns = [100,500,5000,100000,1000000]
    ps = list(primes(max(ns)))
    results = {n: [] for n in ns}
    W = 1
    for z in [1,2,3,5,7,11,13]:
        W *= z
        extrema = bounds(W)
        for n in ns:
            results[n].append(evaluate(n,ps,z,W,extrema))
    for n in ns:
        print("071 N, raw cap, best (cap, cutoff, min left, tail capacity)",
              n,results[n][0][0],min(results[n]))
if __name__ == '__main__':
    main()
