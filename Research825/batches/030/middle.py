"""ID 198. Verify shadow and Pauli dual certificates over the rationals."""
from fractions import Fraction as Q
from math import comb

def shadow(t):
    # Coefficients of (1-x)^t (1+x)^(11-t)
    c = [1]
    for j in range(11):
        c = [a + (-1 if j < t else 1)*b for a,b in zip(c+[0],[0]+c)]
    return c

def pauli(t):
    return [(-1)**(t-i)*comb(t,i)*2**i if i <= t else 0
            for i in reversed(range(12))]

def dot(a,b):
    return sum(x*y for x,y in zip(a,b))

rows = [shadow(t) for t in (7,8,9)] + [pauli(t) for t in (1,2,4)]
dual = [84,36,40,12,88,3]
c = [dot(row,dual) for row in zip(*rows)]
print("binary dual coefficients", c)
assert c[6:] == [0,0,0,0,0,-9]
assert dot(c[:6],[Q(1,2**i) for i in range(6)]) == Q(9,2)

# A feasible boundary point of these linear tests only.
binary = [Q(1,2**i) for i in range(6)] + [Q(5,224)] + [Q(1,2**i) for i in range(5,0,-1)]
assert all(dot(row,binary) == 0 for row in rows)
assert all(dot(test(t),binary) >= 0 for test in (shadow,pauli) for t in range(12))
print("binary boundary Pauli tests 1 to 5", [str(dot(pauli(t),binary)) for t in range(1,6)])
def small(d):
    return sum(Q((-1)**i * comb(11,i),d**i) for i in range(6))
assert small(3) == -Q(40,81)
print("ternary leakage required at binary boundary", -small(3)/2)
full = [Q(1,6**min(i,11-i)) for i in range(12)]
assert all(dot(shadow(t),full) >= 0 for t in range(12))
print("six-level direct even shadows", [str(dot(shadow(t),full)) for t in range(0,12,2)])
