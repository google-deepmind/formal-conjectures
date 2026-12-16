"""ID 115. Exact cyclic occupancies, event search and factorial test."""
from fractions import Fraction
from itertools import combinations
from math import factorial


def load(A, theta):
    p, q = theta.numerator, theta.denominator
    x = sorted(p*a % q for a in A)
    n = len(x)
    x += [v+q for v in x]
    j = ans = 0
    for i in range(n):
        while j < i+n and n*(x[j]-x[i]) < q:
            j += 1
        ans = max(ans, j-i)
    return ans


def optimum(A):
    n = len(A)
    D = {abs(a-b) for a,b in combinations(A, 2)}
    events = {Fraction(0), Fraction(1)}
    for d in D:
        for i in range(d):
            for e in (0,1,n-1):
                events.add(Fraction(i*n+e, n*d))
    events = sorted(events)
    assert load(A,Fraction(0)) == n
    best = min((load(A,t), t) for t in events[:-1])
    interior = min(load(A,(a+b)/2) for a,b in zip(events,events[1:]))
    assert best[0] <= interior
    return best


def main():
    assert optimum([0,1,3])[0]==2
    for digits in range(3,7):
        for d in (1,2,3):
            A = [a for a in range(2**digits) if a.bit_count()<=d]
            best,t = optimum(A)
            assert load([9-7*a for a in A],t/7)==best
            print('115 bits, weight, size, optimum, theta:',digits,d,len(A),best,t)
    for m in (8,16,32,64,128):
        n = 2**m
        for d in (1,3,m):
            h = max(24*d, m+1)
            assert n*(4*d)**h < factorial(h)
    print('115 factorial tests:',15)


if __name__ == '__main__':
    main()
