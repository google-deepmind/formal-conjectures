import sys
sys.dont_write_bytecode=True
from lucas import *
# independent Fibonacci fast doubling
def fib(k,m):
    a,b=0,1
    for bit in bin(k)[2:]:
        c,d=a*(2*b-a)%m,(a*a+b*b)%m
        a,b=(c,d) if bit=='0' else (d,(c+d)%m)
    return a
count={1:0,-1:0}
assert V(1,2,4)==3 and V(1,5,25)==11
for p in primes(500000):
    if p in (2,5):continue
    s=symbol(1,p)
    m=p*p
    t=V(1,p,m)
    assert t%p==1
    assert (t-1)*(t+1)%m==(5*(fib(p,m)**2-1))%m
    assert (t==1)==(fib(p-s,m)==0)==passes(1,p)
    assert t!=1
    count[s]+=1
print(652,count,'unramified odd primes checked')
