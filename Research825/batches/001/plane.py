"""Finite witness and exhaustive upper bound for row 007. Python 3.11+."""
from itertools import product

# Bits indexed by 5y+x. Every nonhorizontal affine line has x = slope*y + offset.
lines = [sum(1 << (5*y + (a*y+b)%5) for y in range(5))
         for a,b in product(range(5), repeat=2)]
rows = [mask for mask in range(32) if mask.bit_count() <= 3]
assert len(lines)==25 and len(rows)==26

def main():
    maximum = 7  # sets without any collinear triple have at most seven points
    hits = 0
    visited = 0
    for r1,r2,r3,r4 in product(rows, repeat=4):
        visited += 1
        mask = 7 | (r1 << 5) | (r2 << 10) | (r3 << 15) | (r4 << 20)
        size = mask.bit_count()
        if size < maximum or any((mask & line).bit_count() >= 4 for line in lines):
            continue
        if size > maximum:
            maximum, hits, witness = size, 0, mask
        hits += 1
    assert visited == 26**4
    assert maximum == 11 and hits == 470
    A = {(i%5, i//5) for i in range(25) if witness >> i & 1}
    # Independent witness test using all starts and nonzero steps, no line masks.
    tests = 0
    for x,y,dx,dy in product(range(5), repeat=4):
        if dx==dy==0:
            continue
        tests += 1
        assert not all(((x+j*dx)%5,(y+j*dy)%5) in A for j in range(4))
    assert tests == 600 and len(A)==maximum
    print('Candidates',visited,'normalized maximizers',hits,'maximum',maximum)
    print('Witness',sorted(A),'steps checked',tests)

if __name__=='__main__':
    assert __debug__
    main()
