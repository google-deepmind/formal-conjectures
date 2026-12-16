"""ID 303. Certify the finite log-envelope over 0 < c < 120000, epsilon >= 0."""
from math import gcd
from fractions import Fraction as Q

N = 120000
rad = [1]*N
for p in range(2, N):
    if rad[p] == 1:
        for i in range(p, N, p):
            rad[i] *= p
order = sorted(range(1, N), key=rad.__getitem__)
# Reversed addends produce the same line. Equal coprime addends give only (1,1,2).
hits = []
for c in range(3, N):
    if c == rad[c]:
        continue
    for a in order:
        bound = 2*rad[a]*rad[c]
        if bound >= c:  # b > a, hence rad(b) >= 2
            break
        if a+a >= c or gcd(a, c) != 1:
            continue
        r = rad[a]*rad[c-a]*rad[c]
        if r < c:
            hits.append((a, c-a, c, r))
assert (len(hits), sum(row[2] for row in hits)) == (456, 18407904)
lines = [(1,1,2,2)] + hits
print("303: hits and sum c", len(hits), sum(row[2] for row in hits))


def score(row, eps):
    _, _, c, r = row
    m, n = eps.numerator, eps.denominator
    return Q(c**n, r**(n+m))  # monotone nth power


A = (343, 59049, 59392, 1218)
B = (1, 4374, 4375, 210)
C = (1, 1, 2, 2)
for k, head in [(0,[A]), (61,[A,B]), (62,[B,A]), (83,[B,C]), (84,[C,B])]:
    eps = Q(k,128)
    best = sorted(lines, key=lambda row: score(row,eps), reverse=True)
    assert best[:len(head)] == head
    assert all(score(w,eps)>score(best[i+1],eps) for i,w in enumerate(head))
    print("303: eps",eps,"certified leading lines",head)
# Divergence witness at n = 2*3^k. Check the valuation and n = 2 boundary.
for k in range(13):
    n = 2*3**k
    assert pow(2,n,3**(k+2)) % 3**(k+1) == 1
    assert pow(2,n,3**(k+2)) != 1
print("303: 13 valuations checked")
