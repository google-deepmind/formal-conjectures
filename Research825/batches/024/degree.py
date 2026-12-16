"""ID 125. Mod-4 seed audit, degree raising and block counts."""
from itertools import product
from collections import Counter

# Numerical orbit data adapted to hex from ArtinQuintic/Mod4FormH.lean at
# https://github.com/hhmm-umr/artin-quintic-counterexample/tree/ee1929c4d2b96e86f11b0954eb072a0b0ba7cb07
# Copyright 2026 The Artin Quintic Green 98 Lean Authors.
# Apache-2.0, see ../../LICENSE. The Python audit uses all parity vectors.
# Each word encodes coefficient, then five indices. a stands for ten.
words = """1aaaaa 1aaaa9 1aaa99 1a9999 199999 199998 1a9988 1a9888
199888 288888 1aa987 1a9987 199987 199887 1a9877 198877
188877 1a8777 3aa876 2a9876 399876 2a8876 198876 188876
188776 3aaa85 3aa985 399885 3a8885 3aa875 3a9875 3a8775
387775 388765 399855 398855 388855 398755 388755 387755
3a8555 387555 3aa854 2a9854 399854 3a8854 398854 298754
388754 287654 3a8554 398554 388554 387554 385554 2a8544
398544 388544 287544 385444 1a8543 298543 188543 187543
185543 298752 188752 387652 387542""".split()
assert len(words)==69
H = Counter()
for shifts in product(range(3),repeat=4):
    perm = [3*((i//3+shifts[3])%3)+(i+shifts[i//3])%3 for i in range(9)]+[9,10]
    for word in words:
        c,*indices = [int(x,16) for x in word]
        H[tuple(sorted(perm[i] for i in indices))] += c
assert len(H)==1427
# Collect both parity values and derivative values as multilinear masks.
value = [0]*2048
grad = [0]*2048
for term,c in H.items():
    value[sum(1<<j for j in set(term))] += c
    if c%2:
        for i,j in enumerate(term):
            grad[sum(1<<k for k in set(term[:i]+term[i+1:]))] ^= 1<<j
for i in range(11):
    for u in range(2048):
        if (u>>i)&1:
            value[u] += value[u^(1<<i)]
            grad[u] ^= grad[u^(1<<i)]
assert all(value[u]%2 or (value[u]%4==2 and grad[u]==0) for u in range(1,2048))
print('125 seed mod-4 counts',sorted(Counter(x%4 for x in value[1:]).items()))
# Arithmetic range of the valuation recursion.
for k in range(1,8):
    levels = [(i+5**(k-1)*j) for j in range(5) for i in range(5**(k-1))]
    assert sorted(levels)==list(range(5**k))
for D in (1,5,25):
    q=2**D
    for z in range(-1024,1025):
        assert pow(z,q,q)==z%2
    for extra in range(1,100,2):
        d=4*D*q+extra
        u=D*q+(d*pow(q,-1,D)%D)*q
        t=(d-u)//D
        assert t%2 and D*t+u==d and u%q==0 and 2*D*t>=d
    print('125 D, d, t, variables',D,d,t,(d//D)*t*27**(1 if D==5 else 2 if D==25 else 0))
