"""Entry 005. Integer-only Ulam sieve, independent convolution and upper bound."""
from hashlib import sha256
from array import array
import sys


def sieve(limit):
    """Bit m of seen and once tracks positive and unit pair count at m."""
    members = seen = once = 0
    mask = (1 << (limit + 1)) - 1
    u = 1
    while u <= limit:
        fresh = (members << u) & mask
        once = (once & ~fresh) | (fresh & ~seen)
        seen |= fresh
        members |= 1 << u
        # The next representation must use only previous terms.
        once &= ~((1 << (u + 1)) - 1)
        if u == 1:
            u = 2
        elif once:
            u = (once & -once).bit_length() - 1
        else:
            break
    return members.to_bytes((limit + 8) // 8, "little")


def convolution_check(data, limit):
    """Check all unordered multiplicities independently by Kronecker substitution."""
    v = array("I", ((data[n // 8] >> (n % 8)) & 1 for n in range(limit + 1)))
    assert v.itemsize == 4 and limit + 1 < 2**32
    assert list(v[:3]) == [0, 1, 1]
    packed = array("I", v)
    if sys.byteorder != "little":
        packed.byteswap()
    p = int.from_bytes(packed.tobytes(), "little")
    coeff = array("I")
    coeff.frombytes((p * p).to_bytes(4 * (2 * limit + 1), "little"))
    if sys.byteorder != "little":
        coeff.byteswap()
    for n in range(3, limit + 1):
        double = coeff[n] - (v[n // 2] if n % 2 == 0 else 0)
        assert double % 2 == 0
        assert v[n] == (double == 2), n
    h = limit // 2
    core = array("I", v[:h+1])
    if sys.byteorder != "little":
        core.byteswap()
    z = int.from_bytes(core.tobytes(), "little")
    base = array("I")
    base.frombytes((z*z).to_bytes(4*(2*h+1), "little"))
    if sys.byteorder != "little":
        base.byteswap()
    totals = [0, 0, 0]
    kept = [0, 0, 0]
    for n in range(h+1, 2*h+1):
        reps = (base[n] - (v[n//2] if n%2==0 else 0))//2
        k = min(reps, 2)
        totals[k] += 1
        kept[k] += v[n]
    assert kept[2] == 0
    print("Core multiplicities 0, 1, >= 2", totals, "selected", kept)
    return [i for i, bit in enumerate(v) if bit]


def certify(D, m, p, q, steps):
    """Potential certificate for at most (p L + H(0))/q ones per L positions."""
    anchor = sum(1 << (j - 1) for j in D if j <= m)
    mask = (1 << m) - 1
    states = [0]
    for _ in range(m):
        states = [2*x for x in states] + [
            2*x + 1 for x in states if (x & anchor).bit_count() <= 1]
    lookup = {x: j for j, x in enumerate(states)}
    assert len(lookup) == len(states)
    zero = [lookup[(x << 1) & mask] for x in states]
    one = [lookup[((x << 1) & mask) + 1] if (x & anchor).bit_count() <= 1
           else -1 for x in states]
    potential = [0] * len(states)
    for _ in range(steps):
        potential = [max(0, potential[y]-p, potential[z]+q-p if z>=0 else 0)
                     for y, z in zip(zero, one)]
    # Independently recompute each allowed transition using individual offsets.
    for j, x in enumerate(states):
        assert potential[j] >= 0
        nxt = (2 * x) % (1 << m)
        assert potential[j] + p >= potential[lookup[nxt]]
        if sum((x >> (a - 1)) & 1 for a in D if a <= m) <= 1:
            assert potential[j] + p >= q + potential[lookup[nxt + 1]]
    print(m, "lags,", len(states), "states, p/q =", p, "/", q, "H(0) =", potential[0])
    return potential[0]


if __name__ == "__main__":
    assert __debug__
    limit = 200000
    data = sieve(limit)
    terms = convolution_check(data, limit)
    print("Sieve SHA-256", sha256(data).hexdigest())
    for n in (1000, 10000, 100000, limit):
        a = [u for u in terms if u <= n]
        print("N =", n, "count =", len(a), "last =", a[-1],
              "max gap =", max(y-x for x,y in zip(a,a[1:])))
    D = [i for i in terms if i <= 36]
    assert D == [1,2,3,4,6,8,11,13,16,18,26,28,36]
    assert certify(D, 28, 5, 17, 34) == 36
    witness = {0, 2, 5, 7, 12}
    assert all(sum((u-a) % 17 in witness for a in D if a <= 28) <= 1
               for u in witness)
    assert any(sum((u-a) % 17 in witness for a in D) > 1 for u in witness)
    assert certify(D, 36, 9, 32, 87) == 82
