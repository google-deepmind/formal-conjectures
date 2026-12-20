"""ID 405. Python 3, exact arithmetic. No external dependencies."""
def v2(n):
    assert n
    return (n & -n).bit_length() - 1

# Test the refined 2-adic necessary condition on modular roots,
# without assuming a root of the integer equation exists.
for k in range(6, 258, 2):
    t = v2(k)
    B = 2 ** (2*t + 5)
    r = (3 + 2 * (pow(3,k,B)-1-pow(2,k,B)) + B//2) % B
    assert v2(r-3) == t+3
    # F(m) = sum(i**k for i in range(1,m)) - m**k.
    # An odd root mod B/2 has a unique residue mod B.
    def residue(m):
        return (sum(pow(i,k,B//2) for i in range(1,m))-pow(m,k,B//2)) % (B//2)
    assert residue(r) == 0
    assert residue(r ^ (B//2)) == B//4
    if k <= 32:
        s = 0
        roots = []
        for m in range(1, B, 2):
            h = pow(m,k,B//2)
            if (s-h) % (B//2) == 0:
                roots.append(m)
            s = (s + h + pow(m+1,k,B//2)) % (B//2)
        assert roots == [r]
    if k in [6, 8, 16, 32, 256]:
        print(k, r, B)
print("126 exponents, 14 full odd-residue sweeps")
hits = []
for k in range(1,257):
    s = 0
    for m in range(1,514):
        h = m**k
        if s == h:
            hits.append((k,m))
        s += h
assert hits == [(1,3)]
print("integer box:", hits)
