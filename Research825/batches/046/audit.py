"""Cross-check witnesses and quantifiers at the interface of 278, 282 and 283."""
from itertools import product
from collections import Counter

# Independent four-bit clause masks in order - omitted, false, true.
# Words 00,01,10,11 use increasing bits.
masks = (5,10,3,7,11,12,13,14)
def evaluate(formula):
    good = 15
    for bit,mask in enumerate(masks):
        if formula & (1<<bit):
            good &= mask
    return good

def by_witness(f,w):
    x,y = w//2,w%2
    clauses = (not y,y,not x,(not x or not y),(not x or y),x,
               (x or not y),(x or y))
    return all(v or not (f >> j & 1) for j,v in enumerate(clauses))

freq=Counter()
for f in range(256):
    t = evaluate(f)
    for w in range(4):
        assert bool(t>>w&1)==by_witness(f,w)
    freq[t]+=1
assert freq[0]==161 and len(freq)==16
assert sum(v*(v-1)//2 for t,v in freq.items() if t)==584
print('278 independent SAT masks, false/true',freq[0],256-freq[0])

# An odd cycle can evade every tested proper prefix. No fixed cutoff suffices.
def valid(n,m,k):
    return sum(all(row[i] != row[(i+1)%n] for i in range(m) if (i+1)%n<m)
               for row in product(range(k),repeat=m))
for n in (3,5,7,9,11):
    assert valid(n,0,2)==1
    assert all(valid(n,m,2)==2 for m in range(1,n))
    assert valid(n,n,2)==0 and valid(n,n,3)==2**n-2
print('282 proper prefixes versus whole odd cycles',5)
