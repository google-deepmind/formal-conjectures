import sys
sys.dont_write_bytecode=True
from support import *
from math import factorial
# For x in [0,3] Taylor through the zero even coefficient at degree 160.
assert 0<e[0]<=e[1]<3*D and 3**161*D<factorial(161)
v=t=e
for k in range(1,80):
    t=neg(div(mul(t,mul(e,e)),(2*k)*(2*k+1)))
    v=add(v,t)
x=(v[0]-1,v[1]+1)
assert 0<x[0]<=x[1]<D
check(641,x)
gap(641,x)
