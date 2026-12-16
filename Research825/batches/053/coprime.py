"""Integer certificate for local ID 315, the odd branch. Python 3.9+."""
from math import gcd, isqrt, prod

L = 1700
S = 10**80
T = 20
primes = [p for p in range(3, L+1, 2) if all(p % i for i in range(3, isqrt(p)+1, 2))]


def ceil_div(a, b):
    return (a+b-1)//b


def score(a, b, d):
    """Upper bound S*(a/b)**L / d, rounding up at each multiplication."""
    x = ceil_div(S*a, b)
    y = S
    n = L
    while n:
        if n % 2:
            y = ceil_div(x*y, S)
        x = ceil_div(x*x, S)
        n //= 2
    return ceil_div(y, d)


def candidates(p):
    for e in range(1, T):
        sigma = (p**(e+1)-1)//(p-1)
        yield score(sigma, p**e, p**e), sigma
    yield score(p, p-1, p**T), 1


choices = {p: sorted(candidates(p), reverse=True) for p in primes}


def bound(yes, no):
    m = prod(yes)
    total = S
    for p in primes:
        if p in no:
            continue
        v = next(v for v, sig in choices[p] if gcd(sig, m) == 1)
        if p not in yes:
            v = max(v, S)
        total = ceil_div(total * v, S)
    return 4**L * S // total


def tree(yes=(), no=()):
    b = bound(yes, no)
    i = len(yes)+len(no)
    if b >= 10**109 or i == 23:
        return b, yes, no
    p = primes[i]
    return min(tree(yes+(p,), no), tree(yes, no+(p,)))


if __name__ == "__main__":
    worst, yes, no = tree()
    assert worst >= 10**109
    print("minimum lower bound", worst, "in", yes, "out", no)
    # Independent positive-witness test in the box 1 <= a < b <= cap.
    cap = 100000
    s = [0] * (cap+1)
    for d in range(1, cap//2+1):
        for n in range(2*d, cap+1, d):
            s[n] += d
    pairs = [(a, b) for a, b in enumerate(s) if 1 <= a < b <= cap and s[b] == a]
    assert (220, 284) in pairs
    assert all(gcd(a, b) > 1 for a, b in pairs)
    print("pairs", len(pairs), "coprime", 0)
