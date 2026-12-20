"""Binary polynomial arithmetic for a half-graph in a perfect closure."""
D=120
def mul(x,y,P):
    a=0
    while y:
        if y&1:a^=x
        x<<=1
        if x>>D:x^=P
        y>>=1
    return a
def fr(x,n,P):
    for _ in range(n):x=mul(x,x,P)
    return x
def pgcd(a,b):
    while b:
        while a and a.bit_length()>=b.bit_length():a^=b<<(a.bit_length()-b.bit_length())
        a,b=b,a
    return a
def irreducible(P):
    return fr(2,D,P)==2 and all(pgcd(P,fr(2,D//q,P)^2)==1 for q in (2,3,5))
P=next((1<<D)+k for k in range(1,10000,2) if irreducible((1<<D)+k))
def trace(x,n):
    t=0
    for _ in range(D//n):
        t^=x
        x=fr(x,n,P)
    return t
def generator(n):
    for i in range(D):
        c=trace(1<<i,n)
        if all(fr(c,m,P)!=c for m in range(1,n) if n%m==0):return c
    raise AssertionError
degrees=[2,4,8,24,120]
C=[generator(n) for n in degrees]
assert all(fr(c,n,P)==c for c,n in zip(C,degrees))
# At c, the t-c valuation of (t^(2^e)-c)/(t-c) is 2^e-1 or -1.
# If c is fixed the ratio is exactly (t-c)^(2^e-1).
for i,c in enumerate(C):
    for e in range(2,D+1,2):
        v=(1<<e)-1 if fr(c,e,P)==c else -1
        assert (v%3==0)==(e%degrees[i]==0)
table=[''.join(str(int(fr(c,e,P)==c)) for e in degrees) for c in C]
assert table==['0'*i+'1'*(5-i) for i in range(5)]
print(614,hex(P),C,table)
