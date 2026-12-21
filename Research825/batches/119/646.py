from math import isqrt,prod
N=2**21
f=list(range(N+1))
for q in range(2,isqrt(N)+1):
    if f[q]==q:
        for i in range(q*q,N+1,q):
            if f[i]==i:f[i]=q
for j in range(5,21):
    X=2**j
    total=twins=sign=sq=semi=raw=0
    for m in range(X+1,2*X+1):
        p=m-2
        if f[p]!=p:continue
        q=f[m]
        twins+=q==m
        if q**3<=2*X:continue
        total+=1
        if q==m:
            sign-=1
            raw+=2
        else:
            assert f[m//q]==m//q
            sign+=1
            semi+=1
            if q*q==m:
                sq+=1
                raw+=1
    assert raw-sq==total-sign==2*twins
    print(646,X,twins,semi,sq,sign)
# Finite fixed local sieves, counterexamples with prime first coordinate.
for B in [3,5,7,11,13,17,19,23,29,31]:
    ps=[q for q in range(2,B+1) if f[q]==q]
    q=next(i for i in range(B+1,2*B) if f[i]==i)
    p=next(p for p in range(q-2,N-1,q) if p>q and f[p]==p and all((p+2)%t for t in ps))
    assert q<p+2 and (p+2)%q==0
    print('local',B,q,p)
