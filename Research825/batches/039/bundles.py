"""ID 245. Test Chern-number necessary conditions only. Python 3, stdlib."""
from math import factorial
from collections import Counter


def obstruction(D, p):
    if not D:
        return None
    s = 1
    while D % (p*p) == 0:
        D //= p*p
        s *= p
    if D % p == 0:
        return 2*p*s
    if pow(D, (p-1)//2, p) != 1:
        return (p+1)*s
    return None


def traces(h, c, n):
    # Falling product reduced to u*x+v modulo x^2-h*x+c.
    u, v = 0, 1
    for i in range(n):
        u, v = (h-i)*u+v, -c*u-i*v
        yield h*u+2*v


def run():
    n = 64
    F = [factorial(i) for i in range(n+1)]
    primes = (3, 5, 7, 11, 13)
    denominators = {}
    for p in primes:
        power = 1
        for j in range(1, n+1):
            t = j
            while t % p == 0:
                t //= p
                power *= p
            denominators[p, j] = power
    hist = Counter()
    for h in (0, -1):
        passed = []
        for c in range(-2048, 2049):
            ts = list(traces(h, c, n))
            for p in primes:
                actual = next((j for j, t in enumerate(ts, 1)
                               if t % denominators[p, j]), None)
                pred = obstruction(h*h-4*c, p)
                assert actual == (pred if pred and pred <= n else None), (h,c,p,actual,pred)
                hist[p, actual] += 1
            if c > 0 and all(ts[j-1] % F[j] == 0 for j in range(1, 8)):
                passed.append(c)
        print(h, len(passed), passed[:10])
    print("checked pairs x primes", sum(hist.values()))
    for p in primes:
        print(p, {j: hist[p,j] for j in range(1,n+1) if hist[p,j]}, "pass", hist[p,None])


if __name__ == "__main__":
    run()
