from sympy import primerange
B=5000
S=set(primerange(5,B+1))
def gen(p,r):
    n=(pow(p,r)-1)//(p-1)
    if n%27==0:return None
    while n%3==0:n//=3
    qs=set()
    for q in pot[r]:
        if n%q==0:
            qs.add(q)
            while n%q==0:n//=q
    if n==1:return qs
pot={r:[q for q in S if q==r or q%r==1] for r in primerange(3,B+1) if r*2<B}
pot={r:qs for r,qs in pot.items() if any(q!=r for q in qs)}
links={p:[(r,A) for r in pot if (A:=gen(p,r)) is not None] for p in S}
while True:
    T={p for p in S if any(A<=S for r,A in links[p])}
    print(605,len(S),len(T),5 in T,sum(any(5 in A and A<=T for r,A in links[p]) for p in T))
    if S==T:break
    S=T
print(sorted(S)[:35])
