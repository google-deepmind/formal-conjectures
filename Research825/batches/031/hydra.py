"""ID 205, tests of a context-free certificate obstruction and the actual seed."""
from functools import lru_cache

def direct(a, t):
    gain = low = 0
    for _ in range(t):
        gain += 2 - 3 * (a & 1)
        low = min(gain, low)
        a += a >> 1
    return a, gain, low

@lru_cache(None)
def power(t):
    return 3**t

def block(x, t):
    # Kuperberg's split with total and minimum prefix counters.
    if t <= 128:
        return direct(x, t)
    h = t // 2
    q, r = divmod(x, 1 << h)
    y, u, v = block(r, h)
    z, w, m = block(y + q * power(h), t-h)
    return z, u+w, min(v, u+m)

def pumped(j):
    # ternary 2 0^t 2^t 0, t = 1+2j
    z = 3**(1+2*j)
    return 6*z*z + 3*z - 3

def attack():
    x, b, low = direct(8, 5)
    assert (x, b, low) == (pumped(0), 7, 0)
    d = 3
    y, gain, _ = direct(x, d)
    l = b + gain + 1
    assert l == 11
    # Complete residue coverage at the needed precision
    assert {pumped(j) % (1 << (d+l)) for j in range(1 << l)} == set(
        range(x % (1 << d), 1 << (d+l), 1 << d))
    j = 0
    for k in range(l):
        if (direct(pumped(j), d)[0]-1) % (2 << k):
            j += 1 << k
        assert (direct(pumped(j), d)[0]-1) % (2 << k) == 0
    u = pumped(j)
    assert direct(u, d+l-1)[2] == -b
    assert direct(u, d+l)[2] == -b-1
    print('205 pumped t, start credit, first negative step', 1+2*j, b, d+l)

if __name__ == '__main__':
    attack()
    for x in range(32):
        assert direct(x, 2049) == block(x, 2049)
    n = 2**20
    a, b, m = block(8, n)
    assert m == 0
    print('205 steps, balance, bit length, low 64 bits', n, b, a.bit_length(), hex(a % 2**64))
