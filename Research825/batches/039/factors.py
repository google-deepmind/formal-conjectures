"""ID 244. Lower bounds from prime tails, valid for every positive value."""
from fractions import Fraction
from math import prod, isqrt

def primes(N):
    flags = bytearray([1])*(N+1)
    for p in range(2,isqrt(N)+1):
        if flags[p]:
            flags[p*p::p] = bytes((N-p*p)//p+1)
    return [p for p in range(2,N+1) if flags[p]]

ps = primes(10**6)
scale = 10**21
def length(r):
    n = prod(ps[:r])
    lo = scale//n
    for j in range(r,len(ps)):
        lo += scale//ps[j]
        m = j-r+2
        if lo+m > scale:
            if lo <= scale:
                total = Fraction(1,n) + sum(Fraction(1,p) for p in ps[r:j+1])
                if total <= 1:
                    continue
            return m,ps[j]
    raise ArithmeticError
for r in (1,2,3,4,5,6,8,10,12,15,20,25,30):
    m,p=length(r)
    print("244 primorial cutoff, min total terms by tail, last prime",ps[r-1],m,p)

A=[2,3]
for step in range(7):
    P=prod(A)
    assert sum(P//a for a in A)==P-1
    for d in (1,P-1,P+1,P*P-1):
        B=A+[P+d, P+(P*P-1)//d]
        Q=prod(B)
        assert len(B)==len(set(B)) and sum(Q//a for a in B)==Q+1
    A.append(P+1)
print("244 verified ordered two-step completions",4*(step+1))

# Product of odd factors B, count a of 3 mod 4 terms and even factor 2r.
# At value v the number of 1 mod 4 terms is v mod 4.
from itertools import combinations
checked=0
for r in (1,3,5,7):
    for k in range(9):
        for xs in combinations(range(3,35,2),k):
            B=prod(xs)
            a=sum(x%4==3 for x in xs)
            sign=(B*B-1)//8 + ((r-1)//2)*((B-1)//2)+a*(a-1)//2
            if sign%2:
                continue
            num=(B-1)//2+r*sum(B//x for x in xs)
            assert (num-r*B*(k-a))%4==0
            checked+=1
print("244 admissible Jacobi sign tests",checked)
