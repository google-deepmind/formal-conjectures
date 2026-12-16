"""ID 351. Integer-only kill ranges for two external upper estimates."""
from math import isqrt

def prime(p):
    return p>=2 and all(p%d for d in range(2,isqrt(p)+1))

def last(p,B):
    lo,hi=0,B
    while lo+1<hi:
        z=(lo+hi)//2
        if z**p+2 < B:
            lo=z
        else:
            hi=z
    assert lo**p+2 < B <= (lo+1)**p+2
    return lo

def run(k,low):
    B=2**k
    primes=[p for p in range(low,k) if prime(p)]
    all_count=mod8=survive=0
    for p in primes:
        top=last(p,B)
        all_count+=max(0,top-1)
        # 2-adic obstruction leaves y = 7 mod 8.
        if top<7:
            continue
        masks=[(q,{r for r in range(q) if (pow(r,p,q)+2)%q
                    in {s*s%q for s in range(q)}}) for q in (3,5,7,11,13,17,19,23,29)]
        for y in range(7,top+1,8):
            mod8+=1
            if all(y%q in good for q,good in masks):
                survive+=1
                x2=y**p+2
                t=isqrt(x2)
                assert t*t < x2 < (t+1)**2,(p,y)
    print('351 log2 ceiling, first exponent, largest y, cases, mod8, isqrt',
          k,low,last(low,B),all_count,mod8,survive)

run(68,3)
run(205,17)
# Local obstructions alone leave fake candidates in every finite residue test.
D=8*3*5*7*11*13*17*19*23*29
for p in (3,5,17,911):
    assert (pow(D-1,p,D)+2)%D==1
    assert (-1)**p+2==1
assert 2**205<10**1000
