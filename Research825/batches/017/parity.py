"""Finite cross-checks for the even projector on u in p=2u+1."""
from fractions import Fraction as Q
from itertools import product
from math import factorial, isqrt, prod

LIM = 10**6
least = list(range(LIM+1))
for p in range(2, isqrt(LIM)+1):
    if least[p] == p:
        for j in range(p*p, LIM+1, p):
            if least[j] == j:
                least[j] = p

omega = bytearray(LIM+1)
sqfree = bytearray(LIM+1)
sqfree[1] = 1
rows = {}
for n in range(2, LIM+1):
    p = least[n]
    m = n//p
    omega[n] = 1 + omega[m]
    sqfree[n] = sqfree[m] and m % p != 0
    if n == p and n > 2:
        u = n//2
        assert omega[n-1] == omega[u]+1
        assert sqfree[n-1] == (u%2 and sqfree[u])
        row = rows.setdefault((n-1)//100000,[0]*4)
        row[0] += 1
        row[1] += omega[n-1] % 2
        row[2+(omega[u]%2)] += sqfree[n-1]
for j,r in sorted(rows.items()):
    print("087 upper endpoint, odd primes, odd Omega(p-1), squarefree odd, squarefree even",100000*(j+1),*r)
assert sum(r[0] for r in rows.values()) == 78497
assert omega[40] == 4 and len({2,5}) == 2
assert omega[72] == 5 and not sqfree[72] and least[73] == 73

v = Q(91,500)
assert 2*(Q(1,11)+Q(1,3*11**3)) > v
assert Q(5,2) >= Q(6,5)+1 and Q(6,5)/(6*Q(11,5)) < Q(1,4)
assert 720**20 < 2**495 * v**124
print("087 logarithmic exponent upper bound", Q(495,20)+2)

# A scaled model with six ordinary slots and two groups of mark primes.
ordinary = (3,5,7)
groups = ((11,13,17),(19,23,29))
def marked(group,exps):
    d = sum(k>0 for k in exps)
    V = sum(Q(1,p) for p in group)
    return Q(d,2**(d-1))/V if d else Q(0)

def ordinary_weight(exps,r):
    return Q(1,prod(factorial(k) for k in exps)) if sum(exps)==r else Q(0)

def group_choices(group):
    for e in product(range(3),repeat=len(group)):
        if any(e):
            yield prod(p**k for p,k in zip(group,e)), (-1)**sum(e), marked(group,e)

count = [0,0]
mass = [Q(0), Q(0)]
linear = [Q(0), Q(0)]
for exps in product(range(7),repeat=len(ordinary)):
    a = ordinary_weight(exps,6)
    if a==0:
        continue
    f = prod(p**k for p,k in zip(ordinary,exps))
    for (r,er,wr),(s,es,ws) in product(*(group_choices(G) for G in groups)):
        u = f*r*s
        e = er*es
        w = a*wr*ws
        plus,minus = w*(1+e)/2, w*(1-e)/2
        assert plus+minus==w and min(plus,minus)==0
        # Removing a designated ordinary slot, including repeated primes.
        b = sum(ordinary_weight([k-int(i==j) for j,k in enumerate(exps)],5)/6
                for i,k in enumerate(exps) if k)
        assert plus==b*wr*ws*(1+e)/2
        count[e==-1] += 1
        for i,weight in enumerate((plus,minus)):
            mass[i] += weight/u
        linear[0] += w/u
        linear[1] += e*w/u
assert all(mass) and all(2*mass[i]==linear[0]+(-1)**i*linear[1] for i in range(2))
print('087 toy even and odd supports',*count)
