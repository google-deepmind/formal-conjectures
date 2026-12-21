import sys
sys.dont_write_bytecode=True
from arithmetic import *
from fractions import Fraction
from collections import Counter
from itertools import product
def coeffs(ps):
    C=[1]
    for p in ps:
        yes=p-1
        no=p*p-yes
        C=[no*x+yes*y for x,y in zip(C+[0],[0]+C)]
    return C
ps=[3,5,7,11]
N=1
for p in ps:N*=p*p
D=Counter(sum(pow(a,p-1,p*p)==1 for p in ps) for a in range(1,N+1))
assert [D[i] for i in range(len(ps)+1)]==coeffs(ps)
print(659,N,sorted(D.items()))
ps=list(primes(1000))[1:]
C=coeffs(ps)
den=sum(C)
assert Fraction(sum(i*c for i,c in enumerate(C)),den)==sum(Fraction(p-1,p*p) for p in ps)
print('primes through 1000, floor million times probability of zero hits',10**6*C[0]//den)
X=10**6
hits=bytearray(X+1)
for p in ps:
    for r in range(1,p):
        t=pow(r,p,p*p)
        for j in range(t,X+1,p*p):hits[j]+=1
print('prefix',X,sorted(Counter(hits[1:]).items()))
assert all(hits[a]==sum(pow(a,p-1,p*p)==1 for p in ps) for a in range(1,501))

# Compare adjacent counts and their overlap, grouped by CRT residues.
ps=[3,5,7,11]
joint=Counter({(0,0,0):1})
for p in ps:
    M=p*p
    b=p-1
    r=sum(F(t,p)==0 for t in range(1,p-1))
    local={(0,0,0):M-2*b+r,(1,0,0):b-r,(0,1,0):b-r,(1,1,1):r}
    new=Counter()
    for (i,j,k),c in joint.items():
        for (u,v,w),d in local.items():
            new[i+u,j+v,k+w]+=c*d
    joint=+new
def mask(a):
    return sum(1<<i for i,p in enumerate(ps) if pow(a,p-1,p*p)==1)
observed=Counter()
left=mask(0)
for a in range(N):
    right=mask(a+1)
    observed[left.bit_count(),right.bit_count(),(left&right).bit_count()]+=1
    left=right
assert observed==joint and sum(observed.values())==N
assert Counter({i:sum(c for (u,v,w),c in observed.items() if u==i)
                for i in D})==D
print('659 joint CRT support',len(joint),'of',N,'no overlap',
      sum(c for (i,j,k),c in joint.items() if k==0))
