"""290. Exact constant and quantifier checks only, no analytic or Lean claim."""
from fractions import Fraction as Q
from math import factorial


def bounds(offset):
    # cos(x) or sin(x)/x, x^2 = 1/2. Strict alternating-series bounds.
    terms = [Q((-1)**k, 2**k * factorial(2*k + offset)) for k in range(10)]
    assert all(abs(a) > abs(b) for a, b in zip(terms, terms[1:]))
    return sum(terms), sum(terms[:-1])


cl, cu = bounds(0)
sl, su = bounds(1)
assert min(cl, sl) > 0
lo, hi = Q(3, 2) - cu/sl, Q(3, 2) - cl/su
phi = lambda h: (906250*h - 1080) / 904171
assert Q(67250, 100000) < lo < hi < Q(67251, 100000)
assert Q(67285, 100000) < phi(lo) < phi(hi) < Q(67286, 100000)
# First fraction in the open interval (H,Phi4) by increasing denominator.
for q in range(1, 1001):
    p = int(q * lo) + 1
    if Q(p, q) < phi(lo):
        assert hi < Q(p, q)
        break
    assert Q(p, q) >= phi(hi)
else:
    raise ArithmeticError
print("290: min-denominator c =", Q(p, q), "H <", hi, "Phi4 >", phi(lo))
# An abstract binary sequence of dyadic blocks with alternating densities.
# Each block has twice the size of its predecessor. Overall density stays
# above Phi4 even at the end of bad blocks. Dyadic lower bound fails there.
s = n = 0
for k in range(60):
    size = 5 * 2**k
    good = (3 if k % 2 else 5) * 2**k
    # Put all good points first, so the minimum is at a block endpoint.
    s, n = s + good, n + size
    assert Q(s, n) > phi(hi)
    if k % 2:
        assert Q(good, size) < lo
print("290: 60 synthetic blocks, 30 failures of the dyadic inference")
