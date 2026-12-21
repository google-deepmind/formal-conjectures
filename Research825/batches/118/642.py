import sys
sys.dont_write_bytecode=True
from support import *
from math import comb
# beta integral recurrence and derivative at exponent one
a=b=Q(1)
s=Q(0)
for k in range(360):
    if k<=16:
        assert b==sum(Q((-1)**j*comb(k,j),(2*j+1)**2) for j in range(k+1))
    s+=b/2**(k+1)
    a*=Q(2*k+2,2*k+3)
    b=b*Q(2*k+2,2*k+3)+a/(2*k+3)
x=enclose(s,s+Q(1,2**360))
check(642,x)
gap(642,x)
