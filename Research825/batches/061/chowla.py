"""ID 355. Exact binary model checks and a Liouville sieve. No dependencies."""
from itertools import product
from math import prod

def model(k):
    r = k//2
    # r initial signs for odd k, or r-1 independent signs for the periodic mask
    # for even k. In either case generate 2k+2 successive positions.
    count = k+1 + (r if k%2 else r-1)
    singles = [0]*(2*k+2)
    pairs = {(i,j):0 for i in range(len(singles)) for j in range(i)}
    sums = [0]*(k+3)
    for bits in product((-1,1), repeat=count):
        if k%2:
            a = [prod(bits[i:i+r]) for i in range(k+1)]
            y = bits[r:]
        else:
            p = bits[:r-1]
            mask = p+(prod(p),)
            a = bits[r-1:]
            y = [mask[i%r] for i in range(k+1)]
        x = [v for u,w in zip(a,y) for v in (u,u*w)]
        for i,v in enumerate(x):
            singles[i] += v
        for i,j in pairs:
            pairs[i,j] += x[i]*x[j]
        for i in range(len(sums)):
            sums[i] += prod(x[i:i+k])
    assert not any(singles) and not any(pairs.values())
    assert sums == [0 if i%2 else 2**count for i in range(k+3)]
    return 2**count

def sieve(M):
    lam = [1]*(M+1)
    composite = bytearray(M+1)
    for p in range(2,M+1):
        if composite[p]:
            continue
        v = p
        while v <= M:
            for j in range(v,M+1,v):
                lam[j] *= -1
                composite[j] = 1
            v *= p
    assert all(lam[i*j] == lam[i]*lam[j] for i in range(1,201) for j in range(1,201))
    return lam

def main():
    print("model assignments", [model(k) for k in range(3,10)])
    N = 2**17
    lam = sieve(N+12*8)
    for d in (1,3,8):
        t = [1]*(N+d)
        row = []
        for k in range(1,13):
            for i in range(N+d):
                t[i] *= lam[i+1+(k-1)*d]
            S, T = sum(t[:N]), sum(t[d:])
            U = sum(lam[n]*lam[n+k*d] for n in range(1,N+1))
            assert all(t[i]*t[i+d] == lam[i+1]*lam[i+1+k*d] for i in range(N))
            assert abs(S+T) <= N+U and abs(S-T) <= 2*d
            assert 2*abs(S) <= N+U+2*d
            row.append(S)
        print(d, row)

if __name__ == "__main__":
    main()
