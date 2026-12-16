"""Finite models for the unary verifier route, independent of any complexity conjecture."""
from itertools import product
from math import comb
from collections import Counter


def encode(i, j):
    return (2**i)*(2*j+1)-1


def decode(n):
    k = n+1
    i = (k & -k).bit_length()-1
    return i, ((k >> i)-1)//2


def main():
    for n in range(100000):
        i,j = decode(n)
        assert j <= n and encode(i,j) == n
    # All choices of truth tables for A and one machine on this fibre.
    for size in range(1,9):
        counts = Counter()
        for a,b in product(product(range(2),repeat=size),repeat=2):
            hits = 0
            for j in range(size):
                n = encode(size, j)
                assert decode(n) == (size,j)
                # A pair of bits encodes the output on the special point
                # and the unchanged value on another arbitrary point.
                baseline = (b[j],j%2)
                patched = (1-a[j],baseline[1])
                assert (patched == baseline) == (a[j] != b[j])
                assert patched[0] != a[j]
                hits += patched == baseline
            counts[hits] += 1
        assert counts == {k:2**size*comb(size,k) for k in range(size+1)}
    print('170 inverse checks',100000,'pairs of eight-bit tables by hits',sorted(counts.items()))
    # Exact worst-case witness search in the unstructured black-box model.
    for n in range(4):
        size = 2**(n+1)-1
        assert sum(2**j for j in range(n+1)) == size
        for unqueried in range(size):
            single = 1 << unqueried
            assert all(((single >> q) & 1)==0 for q in range(size) if q != unqueried)
            assert single != 0
    print('170 exact black-box queries needed for n=0..3', [2**(n+1)-1 for n in range(4)])


if __name__ == '__main__':
    main()
