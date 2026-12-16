"""ID 215. Test interpolation in finite fields and the worst-case degree budget."""


def degree_cost(limit):
    # best[r] is an unbounded knapsack over factors of total degree at most r.
    cost = [0]
    best = [0]
    for d in range(1, limit + 1):
        cost.append(1 + 4 * best[d // 2])
        best.append(max(cost[j] + best[d-j] for j in range(1, d + 1)))
        assert 3 * cost[d] <= 4*d*d - 1
        if d & (d-1) == 0:
            assert 3 * cost[d] == 4*d*d - 1
    print("215 cubic clearing budgets", [(d, cost[d]) for d in (1, 2, 3, 5, 8, 17, 100, limit)])


def mul(a, b, poly):
    # GF(2)[t] bit encoding, modulo the monic polynomial poly.
    prod = 0
    while b:
        if b & 1:
            prod ^= a
        b >>= 1
        a <<= 1
        if a.bit_length() == poly.bit_length():
            a ^= poly
    return prod


def check_field(poly):
    d = poly.bit_length() - 1
    full = range(1, 1 << d)
    short = range(1, 1 << (d//2 + 1))
    # Every nonzero element has an inverse, so the quotient is a field.
    assert all(any(mul(a, b, poly) == 1 for b in full) for a in full)
    for a in full:
        assert any(mul(a, b, poly) in short for b in short)
    return len(full)


if __name__ == "__main__":
    degree_cost(1024)
    examples = (0x3, 0x7, 0xb, 0x13, 0x25, 0x43, 0x83, 0x11b)
    print("215 nonzero elements with balanced rational lifts", sum(map(check_field, examples)))
