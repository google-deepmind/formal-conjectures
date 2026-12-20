"""Use integer linear forms enclosing logarithms for the extended 473 check."""
from math import floor, ceil
from fractions import Fraction as F
from pathlib import Path
src=Path(__file__).parent
records=(src/'blocks.log').read_text().splitlines()
assert len(records)==27
for i,line in enumerate(records,5):
    lo,hi,k,sep,at=line.split()
    assert sep=="at"
    assert (int(lo),int(hi))==(10**6*i+1,10**6*(i+1))
    assert 0<int(k)<=4096 and int(lo)<=int(at)<=int(hi)
Q=10**30
def log_range(x):
    z=F(x-1,x+1)
    s=2*sum(z**j/j for j in range(1,120,2))
    t=s+2*z**121/(121*(1-z*z))
    assert ceil(t*Q)==floor(s*Q)+1
    return floor(s*Q),ceil(t*Q)
l2,h2=log_range(2)
l3,h3=log_range(3)
D,W=15*32000000,1054
for k in range(1,176252):
    a=k*l2//h3+1
    assert (a-1)*h3<k*l2 and a*l3>k*h2
    if k==176251:
        assert (a*h3-k*l2)*D*W < Q*k*68
        print('first inconclusive length',k,'odd steps',a)
    else:
        assert (a*l3-k*h2)*D*W>Q*k*68
