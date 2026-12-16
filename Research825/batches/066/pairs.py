"""ID 382. Exact residue deletion thresholds and nonconsecutive prime pairs."""
from functools import lru_cache
from math import isqrt, prod

def sieve(N):
    flags = bytearray([1])*(N+1)
    flags[:2] = bytes(2)
    for p in range(2,isqrt(N)+1):
        if flags[p]:
            flags[p*p::p] = bytes((N-p*p)//p+1)
    return flags

def threshold(K,d):
    flags = sieve(K)
    moduli = tuple(p for p in range(3,K+1) if flags[p] and d%p)
    @lru_cache(None)
    def dp(P):
        if not P:
            return K,()
        options = []
        for p in P:
            m,order = dp(tuple(x for x in P if x!=p))
            n = m+(m-1)//(p-1)
            assert n-n//p==m and n-1-(n-1)//p==m-1
            options.append((n,(p,)+order))
        return min(options)
    size,order = dp(moduli)
    m = size
    for p in order:
        m -= m//p
    assert m==K
    for arr in (range(size), [i*i+i for i in range(size)], [1<<i for i in range(size)]):
        a = list(arr)
        for p in order:
            freq = [0]*p
            for v in a:
                freq[v%p] += 1
            r = freq.index(min(freq))
            a = [v for v in a if v%p!=r]
        assert len(a)>=K
        for p in range(2,K+1):
            if flags[p]:
                assert len({(2*d*v)%p for v in a[:K]})<p
    print(K,d,size,order)

def main():
    for K in (50,38):
        threshold(K,1)
    for d in (3,15,105,prod([p for p,v in enumerate(sieve(50)) if p>2 and v])):
        threshold(50,d)
    # P(X): a bit at position p iff p is prime. Retain all p≤N even if p+2k>N.
    N = 2**18
    bound = 151*15
    flags = sieve(N+2*bound)
    bits = int.from_bytes(bytes(sum(flags[i+b]<<b for b in range(8) if i+b<len(flags))
                                for i in range(0,len(flags),8)), "little")
    starts = bits & ((1<<(N+1))-1)
    cnt = [0]+[(starts & (bits>>(2*k))).bit_count() for k in range(1,bound+1)]
    for k in (1,2,3,7,151,bound):
        assert cnt[k] == sum(flags[p]*flags[p+2*k] for p in range(N+1))
    print("counts",len(cnt)-1,"minimum",min((cnt[k],k) for k in range(1,bound+1)),
          "maximum",max((cnt[k],k) for k in range(1,bound+1)))
    print("best common minimum, multiplier",
          max((min(cnt[j*d] for d in range(1,16)),j) for j in range(1,152)))
    assert all(flags[p] for p in (5,7,11))

if __name__=="__main__":
    main()
