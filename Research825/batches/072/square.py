from math import isqrt,prod
def primes(N):
    s=bytearray([1])*(N+1)
    for p in range(2,isqrt(N)+1):
        if s[p]:
            for i in range(p*p,N+1,p):s[i]=0
    return [p for p in range(2,N+1) if s[p]]
ps=primes(50000)
hits=tries=0
for j,q in enumerate(ps):
    r=1
    for n in range(1,j+1):
        r=r*ps[n-1]%(q*q)
        tries+=1
        if (r+1)%q==0:
            hits+=1
            assert pow(r,q-1,q*q)!=1
            assert (r+1)//q%q!=0
            assert (prod(ps[:n])+1)%(q*q)==r+1
print('prime columns, residues, simple hits',len(ps),tries,hits)
# Trial divide completely through the square root in the short prefix.
for n in range(16):
    e=prod(ps[:n])+1
    k=2
    while k*k<=e:
        assert e%(k*k)
        if e%k==0:e//=k
        k+=1
print('all squarefree through n=15')
