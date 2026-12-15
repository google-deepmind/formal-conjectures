"""079. Integral numerators for all sign functions on F_3 x F_3."""
from itertools import product
from collections import Counter
T=range(3)
X=list(product(T,T))
scores=Counter()
for w in product((-1,1),repeat=9):
    f=dict(zip(X,w))
    s=0
    for h in T:
        g={(x,y):f[x,y]*f[(x+h)%3,(y+h)%3] for x,y in X}
        s+=sum(sum(g[x,y]*g[z,y] for y in T)**2 for x,z in X)
    # a(x)=1[x=0], b(y)=f(0,y), c=1 and B=0.
    assert sum(f[0,y]*f[0,y] for y in T)==3
    assert 81<=s<=243
    scores[s]+=1
print('Box average numerators over 243, frequencies:',sorted(scores.items()))
assert sum(scores.values())==512
