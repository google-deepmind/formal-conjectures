"""ID 109. Python 3, no dependencies. Run without -O."""
from fractions import Fraction as F
from itertools import combinations, product
from math import factorial

def check_bounds():
    # m/r >= 469. Certify the exponential comparison by Taylor lower sum.
    t = F(4,25)*469
    prefactor = F(18*60000*10**20*9,4)
    assert sum(t**i/factorial(i) for i in range(110)) > prefactor
    assert 470+F(16*10**10,10**10) == 486 < 500
    p = F(499,1000)
    q = 1-p
    cost = lambda d: p + d*(1+499*p)*q**500 + q**1000
    assert cost(2**480) < F(1,2) < cost(2**481)
    # Independent check of grouped repair probability by finite Bernoulli words.
    for k in range(1,8):
        s = 0
        for w in product((0,1), repeat=2*k-1):
            if any(not any(w[i:i+k]) for i in range(k)):
                s += p**sum(w)*q**(len(w)-sum(w))
        assert s == q**k*(1+(k-1)*p)
    print("Both bounds certified. Grouped miss identity checked through k=7.")

def box(a,b):
    return {(x,y) for x,y in product(range(min(a[0],b[0]),max(a[0],b[0])+1),
                                    range(min(a[1],b[1]),max(a[1],b[1])+1))}

def check_pairs():
    pts = list(product(range(3),repeat=2))
    for w in product(pts,repeat=4):
        x,y = zip(*w)
        assert box((min(x),min(y)),(max(x),max(y))) == set().union(
            *(box(a,b) for a,b in combinations(w,2)))
    print("All 6561 labeled quadruples on the 3x3 grid passed, including ties.")

def check_small_threshold():
    pts = list(enumerate((0,2,3,1,4)))
    rectangles = [box(a,b) for a,b in combinations(pts,2)]
    grid = list(product(range(5),repeat=2))
    assert all(any(b.isdisjoint(pair) for b in rectangles)
               for pair in combinations(grid,2))
    witness = next(T for T in combinations(grid,3) if all(
        not b.isdisjoint(T) for b in rectangles))
    print("Threshold 2 needs exactly 3 hits. Witness", witness)

if __name__ == "__main__":
    check_bounds()
    check_pairs()
    check_small_threshold()
