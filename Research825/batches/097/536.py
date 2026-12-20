"""Palindromic completions, exact residue corrections and covering bounds."""
from collections import Counter
from math import gcd,isqrt

def pal(s):
    return int(s+s[-2::-1])

def complete(prefix,L):
    h=len(prefix)
    # Choose outer correction digits in order from the low end.
    C=int(prefix)*10**(L+h+4)+int(prefix[::-1])
    v=(-C*pow(2*10**h,-1,99))%99
    b,a=divmod(v,10)
    head=prefix+str(a)+str(b)
    C=int(head)*10**(L+h+2)+int(head[::-1])
    assert C%99==0
    return head,C,10**(h+2)

def test(L,ps):
    t=(L-1)//2
    P=[p for j in range(10**t,10**(t+1)) if gcd(p:=pal(str(j)),990)==1]
    ev=[]
    for q in ps:
        bins=Counter(p%q for p in P)
        ev.append(max(abs(q*bins[i]-len(P)) for i in range(q)))
        if q>=10:
            b=(len(str(q))-2)//2
            if b<=t:
                assert max(bins.values())<=10**(t-b)
    print("536 length, units, largest scaled error",L,len(P),max(ev))
    for prefix in ['1','301','718281','9'*37]:
        head,C,H=complete(prefix,L)
        A=[C+H*p for p in P]
        assert all(gcd(y,990)==1 and str(y)==head+str(p)+head[::-1]
                   and str(y)==str(y)[::-1] for p,y in zip(P,A))
        # Sum of the k largest supports is an upper bound for
        # the union of any k prime tests from this interval.
        sizes=sorted((sum(y%q==0 for y in A) for q in ps),reverse=True)
        assert sum(sizes[:10])<len(P)
        survivors=sum(all(y%q for q in ps) for y in A)
        print("536 prefix length, survivors through 199, guaranteed after any ten",len(prefix),
              survivors,len(P)-sum(sizes[:10]))

for j in range(99):
    assert (j+2*((-j*pow(2,-1,99))%99))%99==0
ps=[q for q in range(2,200) if gcd(q,990)==1 and all(q%z for z in range(2,isqrt(q)+1))]
for L in (5,7,9):test(L,ps)

# Cover all ten one-digit centers by assigning a separate prime.
from math import lcm,prod
Q=ps[:10]
D=lcm(*(q-1 for q in Q))
M=prod(Q)
u=sum(-j*(M//q)*pow(2*(M//q),-1,q) for j,q in enumerate(Q))%M
if u==0:u=M
h=D*u
# u mirrored pairs of digits 1 at indices 0,D,...,(u-1)D.
for j,q in enumerate(Q):
    assert pow(10,D,q)==1 and (2*u+j*pow(10,h,q))%q==0
print("536 one-digit center composite construction, symbolic prefix length",h)
