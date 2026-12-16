"""ID 377. Exhaust all m = u^2 p^(2a), p any odd prime not dividing u."""
from math import gcd, isqrt

LIMIT = 1_000_000

def main():
    # Build sigma(u^2) and prime supports of the component factors later.
    sig = [1]*(LIMIT+1)
    for r in range(3,LIMIT+1,2):
        if sig[r] == 1:
            for u in range(r,LIMIT+1,2*r):
                x, s = u, 1
                while x%r == 0:
                    x //= r
                    s = s*r*r+r+1
                sig[u] *= s
    bounds = [(u, 2*u*u//(2*u*u-sig[u])+1) for u in range(1,LIMIT+1,2)
              if 6*u*u<5*sig[u]<10*u*u]
    hi = max(max((9*u*u-1)//(9*u*u-5*sig[u]) for u,b in bounds if 9*u*u>5*sig[u]), max(b for u,b in bounds), isqrt(2*LIMIT*LIMIT))
    tab = bytearray([1])*(hi+1)
    tab[0:2] = bytes(2)
    for p in range(2,isqrt(hi)+1):
        if tab[p]:
            tab[p*p::p] = bytes((hi-p*p)//p+1)
    primes = [p for p in range(3,hi+1,2) if tab[p]]
    def factors(S):
        # Strip prime powers and stop as soon as the remaining factor is prime.
        f = {}
        for r in primes:
            if r*r>S:
                break
            if S%r==0:
                e=1
                while S%r==0:
                    e *= r
                    S //= r
                f[r] = e
        if S>1:
            f[S] = S
        return f

    seen = set()
    tested = pairs = 0
    largest = (0,)
    for u,b in bounds:
        M, S = u*u,sig[u]
        if 9*M > 5*S:
            b = (9*M-1)//(9*M-5*S)
        if 9*M > 5*S and b < 1000:
            ff = {}
            for p in primes:
                if p>b:
                    break
                ff[p] = 1
                while S%(p*ff[p])==0:
                    ff[p] *= p
        else:
            ff = factors(S)
            if 9*M > 5*S:
                ff = {p:e for p,e in ff.items() if p<=b}
        for p in primes:
            if p>b:
                break
            ff.setdefault(p,1)
        for p,pe in ff.items():
            if u%p==0:
                continue
            pairs += 1
            C = (2*M-S)*p-2*M
            assert C != 0
            P = p*p
            while 0 < C*P+S <= (p-1)*M*pe:
                if P>=pe:
                    tested += 1
                    m = M*P
                    largest = max(largest, (m,u,p,P))
                    assert (C*P+S)%(p-1)==0
                    d = (C*P+S)//(p-1)
                    if m%d==0:
                        w = 2*(m//d)-1
                        if w>1 and gcd(m,w)==1:
                            assert S*((P*p-1)//(p-1))*(w+1) == 2*m*w
                            seen.add((u,p,P,m,w))
                P *= p*p
    print("filtered roots, maximum default trial bound",len(bounds),max(b for u,b in bounds))
    print("prime pairs, exponent tests",pairs,tested)
    print("largest (m,u,p,P)",largest)
    print("relaxed hits",sorted(seen))
    assert {row[-2:] for row in seen} == {(3003**2,22021)}
    assert 22021 == 19**2*61 and 3003**2*22021 == 198585576189

if __name__=="__main__":
    main()
