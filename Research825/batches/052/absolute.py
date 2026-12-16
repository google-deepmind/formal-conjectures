"""ID 311. Exact digit prefixes and square-lag coincidences."""
from math import factorial, isqrt

N = 2**15
lags = sorted({(factorial(s)*(2**j + u))**2 for j in range(1,4)
               for s in range(1,j+1) for u in range(j)})
length = N+max(lags)+6
assert max(lags) == 3600

def digits(n,b,m):
    if m <= 32:
        d=[]
        for i in range(m):
            n,c=divmod(n,b)
            d.append(c)
        assert not n
        return d[::-1]
    h=m//2
    q,r=divmod(n,b**h)
    return digits(q,b,m-h)+digits(r,b,h)

def count(data, shifts, l):
    run=0
    totals=[0]*l
    for i in range(N+l-2,-1,-1):
        run=1+run if data[i]==data[i+shifts] else 0
        if i<N:
            for j in range(min(l,run)):
                totals[j]+=1
    assert totals[0]==sum(data[i]==data[i+shifts] for i in range(N))
    return totals

print("311 positions, distinct lags, maximum lag",N,len(lags),max(lags))
for d,b in [(2,2),(3,3),(5,10)]:
    scale=b**length
    t=isqrt(d*scale**2)
    assert t*t<d*scale**2<(t+1)**2
    seq=digits(t%scale,b,length)
    neg=digits((-t-1)%scale,b,length)
    assert all(x+y==b-1 for x,y in zip(seq,neg))
    counts=[count(seq,r,6) for r in lags]
    print("311 sqrt",d,"base",b,"largest counts for lengths 1..6",
          list(map(max,zip(*counts))))

# Unbiased digits do not preclude exact coincidences at every even lag.
seq=[i%2 for i in range(length)]
assert sum(seq[:N])==N//2
assert count(seq,4,6)==[N]*6
