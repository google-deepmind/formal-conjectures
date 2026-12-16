"""ID 241. Check the proposed head-bit criterion against unrestricted grid closure."""
h = 14
M = 1 << h
end = 9*M//4
def passes(e):
    k = h - (e-1).bit_length()
    if e.bit_count() <= k:
        return True
    t = e
    for _ in range(k):
        t ^= 1 << (t.bit_length()-1)
    return e.bit_count() <= h + 1 - t.bit_length() + 3

# Below two the proven classification allows arbitrarily fine intermediate nodes.
# Above two take the closure with both parents on this grid.
A = [v for v in range(M+1, 2*M) if (2*M-v).bit_count() <= h+3-(2*M-v-1).bit_length()]
left = sum(1 << v for v in A)
rev = sum(1 << (end-v) for v in A)
hits = 0
for q in range(2*M, end):
    # Both parents strictly below q is equivalent to |a-b|<1 at this sum.
    e = end-q
    found = bool(left & (rev << (2*q-M-end)))
    assert found == passes(e), (q, e, found)
    if found:
        k = h - (e-1).bit_length()
        u = 1 << (h-k)
        s = (1 << (2*e-u-1).bit_length()) // 2
        a = 5*M//4-s
        b = 2*q-M-a
        if not s:
            assert e == 1  # canonical parents are half a tick off this grid
        else:
            assert left >> a & 1 and left >> b & 1 and abs(b-a)<M
        hits += 1
        left |= 1 << q
        rev |= 1 << (end-q)
print('241 first quarter above two, grid exponent, tested, positive', h, end-2*M, hits)
