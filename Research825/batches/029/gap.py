"""Binary residual blocks for half-size marginals in dimensions 8 and 10."""
from fractions import Fraction as F
from math import comb

for k in (4,5):
    n=2*k
    def coeff(i,j):
        return comb(n-j,i-j) if i>=j else 0
    def delta(i,j):
        return 4**(i-k)*coeff(n-i,j)-coeff(i,j)
    a=[delta(k+2,j)+delta(k+2,k+1)*delta(k+1,j) for j in range(k+1)]
    b=a[-1]
    penalties=[b*coeff(k,j)-a[j] for j in range(1,k+1)]
    assert min(penalties)>=0
    D=2**k
    good=[]
    for t in range(1,D+1):
        bound=a[0]+b*comb(n,k)*F(D-t,t)
        penalty=(t%2)*sum(c*comb(n,j) for j,c in enumerate(penalties,1))
        if bound*t*t>=penalty:
            good.append(t)
    gap=min(3*D//2,2*D-max(good))
    print("residual k, coefficients, penalties, tmax, gap",k,a,penalties,max(good),gap)

# Check the single-site obstruction in the nine-qubit slice.
a=[]
for j in range(10):
    a.append(2**max(0,2*j-9)-sum(comb(j,l)*x for l,x in enumerate(a)))
shadow=sum((-1)**j*(27-4*j)*comb(9,j)*v for j,v in enumerate(a))
assert shadow==-1152
print("nine-qubit exact-support sums and first shadow",a,shadow)
for k in (4,5):
    print("nonminimal gap after one conditioning",k,9*2**(k-2))
assert all(w*(1+7*F(6-w//2,w//2))>36 for w in range(4,8))
print('195 sliced support bound',6**3*44)
