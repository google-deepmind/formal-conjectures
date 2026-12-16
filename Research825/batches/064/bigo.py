"""ID 370: exact dyadic gap moments and a deterministic sparse-outlier model."""
from collections import Counter
from fractions import Fraction
from math import factorial, isqrt

def actual():
    limit = 1 << 23
    sieve = bytearray([1])*(limit+1)
    sieve[:2] = b'\0\0'
    for i in range(2,isqrt(limit)+1):
        if sieve[i]:
            sieve[i*i::i] = bytes((limit-i*i)//i+1)
    blocks = {j: Counter() for j in range(8,22)}
    p = 2
    for q in range(3,limit+1,2):
        if not sieve[q]:
            continue
        j = p.bit_length()-1
        if j in blocks:
            blocks[j][q-p] += 1
        p = q
        if p >= 2**22:
            break
    assert p >= 2**22
    total = 0
    for j,freq in blocks.items():
        size = sum(freq.values())
        total += size
        for r in range(1,j+1):
            assert sum(c*g**r for g,c in freq.items()) <= size*factorial(r)*j**r
        if j in (8,16,21):
            print("actual j, starts, max",j,size,max(freq))
    print("actual total",total)

def model(j):
    X = 2**j
    k = isqrt(j)
    h = j*k*2**(j//(2*k))
    assert h%2==0 and 0<h<X
    a = int(sum((Fraction(j,2*i*2**i) for i in range(1,j+1)),Fraction()))
    B = j**3
    c = B
    freq = {}
    t = 0
    while c:
        t += 1
        nxt = c*(a-1)//a
        freq[2*t] = c-nxt
        c = nxt
    D = sum(g*v for g,v in freq.items())
    copies,left = divmod(X-h,D)
    assert sum(freq.values())==B and D <= 2*a*B and left%2==0 and copies>0
    size = copies*B + left//2 + 1
    assert h + copies*D + left == X
    for r in range(1,k+1):
        s = h**r + copies*sum(v*g**r for g,v in freq.items()) + (left//2)*2**r
        assert s <= size * factorial(r) * (2*j)**r
    print("model j, k, h/j^2, max ordinary gap",j,k,Fraction(h,j*j),max(freq))

if __name__=="__main__":
    actual()
    for j in (64,144,256,400,1024):
        model(j)
