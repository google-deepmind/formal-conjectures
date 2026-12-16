"""ID 241. Independent grid closure and binary-weight test, in units of 2^-18."""
from math import comb

def ceil_power(x):
    return 1 << (x-1).bit_length()

def run(h):
    B = 1 << (h+1)
    small = [B-(1 << j) for j in range(h+1,-1,-1)]
    reachable = bytearray(2*B)
    reachable[0] = 1
    cases = canonical = 0
    for q in range(1,2*B):
        # Search only for witnesses with smaller parent below 1. The other
        # parent is forced, and both parents must lie strictly below q.
        for a in small:
            b = 2*q-B-a
            if a > b:
                break
            if b < q and reachable[a] and reachable[b] and b-a < B:
                reachable[q] = 1
                break
        if q < B:
            assert bool(reachable[q]) == (q in small)
            continue
        d = 2*B-q
        if d % 2: # Test even ticks only, but permit odd ticks as parents.
            continue
        t = 1 << ((d-1).bit_length()-1)
        k = h+1-t.bit_length()
        delta = d-t
        assert t < d <= 2*t
        prediction = delta.bit_count() <= k+2
        assert bool(reachable[q]) == prediction
        cases += 1
        if prediction:
            s = ceil_power(delta)
            n = t.bit_length()-s.bit_length()
            assert t == s << n
            x, y = B-2*t, B-t
            assert y+B-s <= q and 2*q < 2*(y+B)-s
            z = 2*q-B-x-2*t+s
            assert reachable[z] and reachable[B-s] and abs(z-(B-s)) < B
            canonical += 1
    expected = sum(1+sum(comb(h-k-1,j) for j in range(1,min(k+2,h-k-1)+1))
                   for k in range(h))
    assert canonical == expected+1
    print('241 grid exponent, tested, canonical witnesses', h, cases, canonical)

if __name__ == '__main__':
    run(17)
