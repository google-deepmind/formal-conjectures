"""Quantitative singular-series test for the admissible 452 pattern.
Run after 452.py. Its namespace and sieve are reproduced in this script.
"""
from pathlib import Path
# Recompute the full 452 experiment to recover the same offsets and primes.
from runpy import run_path
d=run_path(str(Path(__file__).with_name("452.py")))
H,P=d["H"],d["P"]
r=len(H)
assert r==2150 and max(H)==18876
# Enclose the product through the diameter by rounding each factor to fixed absolute
# precision and rounding each positive product outwards.
scale=1<<96
lo=hi=scale
cut=max(H)
def mul_bounds(num,den):
    global lo,hi
    assert num>0 and den>0
    lower=num*scale//den
    upper=(num*scale+den-1)//den
    assert lower>0
    lo=lo*lower//scale
    hi=(hi*upper+scale-1)//scale
for p in P:
    if p>cut: break
    w=len({h%p for h in H})
    assert w<p
    mul_bounds((p-w)*p**(r-1),(p-1)**r)
assert lo > 255*10**1921*scale
print("singular r, cutoff, floor log10 endpoints",r,cut,len(str(lo//scale))-1,len(str(hi//scale))-1)
# For q>cut, (1-r/q)/(1-1/q)^r <= 1 and log factor >= -r^2/q^2.
# Bound sum over primes <= 10^6 by exact upward rounding.
L=10**6
s=sum((scale*r*r+p*p-1)//(p*p) for p in P if p>cut)
s+=(scale*r*r+L-1)//L
e=(s+scale-1)//scale
print("singular exponent upper",e)
lo//=3**e
a=len(str(lo//scale))-1
b=len(str(hi//scale))
assert 10**a*scale<lo<=hi<10**b*scale
print("singular strict powers of ten",a,b)
# exp(7/10)>201/100 by truncating its positive Taylor series.
from fractions import Fraction as Q
from math import factorial
assert sum(Q(7,10)**i/factorial(i) for i in range(6))>Q(201,100)
# lower endpoint > 10^2240
assert 10**(a+r)>100*7**r*10**2240
print("singular main term for every integer N >= 3 exceeds 10^2240")
