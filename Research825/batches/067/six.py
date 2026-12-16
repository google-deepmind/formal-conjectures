"""ID 385. Segmented exact factor counts and isolation of shift-six pairs."""
from math import isqrt

def primes(N):
    tab = bytearray([1])*(N+1)
    for p in range(2,isqrt(N)+1):
        if tab[p]:
            tab[p*p::p] = bytes((N-p*p)//p+1)
    return [p for p in range(2,N+1) if tab[p]]

def window(z, H=3, width=2**18):
    X = z**10
    lo = X-width-6-H
    size = X+H-lo
    rem = list(range(lo,lo+size))
    omega = bytearray(size)
    rough = bytearray([1])*size
    for p in primes(isqrt(X+H-1)):
        for i in range((-lo)%p,size,p):
            if p<z:
                rough[i]=0
            while rem[i]%p==0:
                rem[i] //= p
                omega[i] += 1
    for i,r in enumerate(rem):
        omega[i] += r>1
    assert min(omega)>0
    pairs = interior = chen = 0
    isolated = [0,0,0]
    witness = {}
    for i in range(H,H+width):
        if omega[i]!=1 or omega[i+6]>2 or not rough[i+6]:
            continue
        chen += 1
        if omega[i+6]==1:
            pairs += 1
            inside = (omega[i+2]==1)+(omega[i+4]==1)
            assert inside<=1
            interior += inside
        if sum(rough[i-H:i+6+H+1]) == 2:
            assert rough[i] and rough[i+6]
            assert all(omega[j]>1 for j in range(i-H,i+7+H) if j not in (i,i+6))
            idx = omega[i+6]
            isolated[idx] += 1
            witness.setdefault(idx,lo+i)
    print(z,pairs,interior,chen,*isolated[1:],witness)

if __name__=="__main__":
    for z in (8,12,16,24):
        window(z)
