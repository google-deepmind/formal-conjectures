"""ID 420. Exact local filter, finite divisibility scan, and the Stephens example."""
from math import gcd, isqrt

def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))

def passes(p, q):
    """Compute u(x) - 1 in the zeta basis, then change to the (zeta-1) basis."""
    m = p*p
    x = q * pow(q-1, -1, m) % m
    a = [0]*p
    a[x % p] = 1
    for j in range(1, p):
        for _ in range(pow(j, -1, p)):
            a = [((1-x)*a[k]+x*a[k-j]) % m for k in range(p)]
    a[0] -= 1
    # zeta^(p-1) = -(1 + zeta + ... + zeta^(p-2)).
    b = [(v-a[-1]) % m for v in a[:-1]]
    # Horner substitution zeta=1+t
    c = [0]*(p-1)
    for v in reversed(b):
        c = [(c[0]+v) % m] + [(c[k]+c[k-1]) % m for k in range(1, p-1)]
    # v_t(p)=p-1, and basis summands have distinct valuations mod p-1.
    assert c[0] == 0 and all(v % p == 0 for v in c[1:])
    return c[1] == 0

def ab(p, q):
    return (q**p-1)//(q-1), (p**q-1)//(p-1)

if __name__ == "__main__":
    residues = {}
    for p in (3, 5, 7, 11, 13, 17, 19, 23):
        allowed = [q for q in range(p*p) if q % p >= 2 and passes(p,q)]
        assert sorted(q % p for q in allowed) == list(range(2, p))
        assert p*p-1 in allowed
        residues[p] = set(allowed)
        print("420 p", p, "allowed mod", p*p, allowed)
    assert residues[3] == {8} and residues[5] == {2,13,24}
    assert residues[7] == {9,11,24,47,48}
    primes = [x for x in range(2, 5001) if prime(x)]
    checked = surviving = 0
    for p in [2, *residues]:
        for q in primes:
            if q <= p:
                continue
            A,B = ab(p,q)
            assert B % A != 0
            checked += 1
            if p != 2 and q % (p*p) in residues[p]:
                surviving += 1
    A,B = ab(17,3313)
    assert gcd(A,B) == 112643 and B % A != 0
    print("420 pairs", checked, "survive parity and lift tests", surviving,
          "divisibility counterexamples 0, Stephens gcd", gcd(A,B))
