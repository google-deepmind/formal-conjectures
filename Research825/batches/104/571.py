"""Finite exclusion of quartic relations for Apery's constant. Standard Python."""
from fractions import Fraction as F
from math import comb
from pathlib import Path
import sys,json,re
if len(sys.argv)>1:
    c=Path(sys.argv[1])/'ComparatorChallenges/RiemannZetaValues'
    m=json.loads(c.with_suffix('.json').read_text())
    name='transcendental_three'
    assert m['solution_module']+'.'+name in m['theorem_names']
    assert set(m['permitted_axioms'])=={'propext','Quot.sound','Classical.choice'}
    solution=(Path(sys.argv[1])/(m['solution_module'].replace('.','/')+'.lean')).read_text()
    assert not re.search(r'\b(axiom|admit|native_decide|sorry|unsafe)\b',solution)
    for s in [solution,c.with_suffix('.lean').read_text(),(Path(__file__).resolve().parents[2]/'catalog/Wikipedia/571.md').read_text()]:
        assert 'theorem transcendental_three : Transcendental ℚ (riemannZeta 3)' in s
N=360
term=lambda k:F(5*(-1)**(k+1),2*k**3*comb(2*k,k))
lo=sum(map(term,range(1,N+1)))
hi=lo+term(N+1)
# Separate Euler transformation via the integral for 1/k^3.
m=768
w=2**m
b=1
total=F(0)
for k in range(1,m+1):
    w-=b
    b=b*(m-k+1)//k
    total+=F((-1)**(k-1)*w,k**3)
assert w==1
eta_lo=4*total/(3*2**m)
eta_hi=eta_lo+F(4,3*2**m)
assert lo<eta_lo<eta_hi<hi
S=10**208
H=10**40
a=[int(lo**j*S) for j in range(5)]
assert all(0<=hi**j*S-a[j]<2 for j in range(5))
B=[[int(i==j) for j in range(5)]+[a[i]] for i in range(5)]
def dot(u,v):
    return sum(x*y for x,y in zip(u,v))
def sub(u,v,c):
    return [x-c*y for x,y in zip(u,v)]
def gs():
    g=[]; d=[]
    for b in B:
        t=b
        for v,r in zip(g,d):
            t=sub(t,v,F(dot(b,v),r))
        g.append(t);d.append(dot(t,t))
    return g,d
k=1
while k<5:
    g,d=gs()
    for j in reversed(range(k)):
        B[k]=sub(B[k],B[j],round(F(dot(B[k],g[j]),d[j])))
    mu=F(dot(B[k],g[k-1]),d[k-1])
    if d[k] >= (F(3,4)-mu**2)*d[k-1]:
        k+=1
    else:
        B[k-1],B[k]=B[k],B[k-1]
        k=max(k-1,1)
g,d=gs()
assert min(d)>105*H**2
print(571,'degree <=4 height <=',H,'minimum squared projection floor',int(min(d)))
