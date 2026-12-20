from math import gcd,prod
from itertools import combinations
F=2**4096+1
ds=[114689,26017793,63766529,190274191361,1256132134125569,
    568630647535356955169033410940867804839360742060818433]
m,r=divmod(F,prod(ds))
assert min(ds+[m])>1 and r==0 and m>1 and all(gcd(a,b)==1 for a,b in combinations(ds+[m],2))
assert pow(2,m-1,m)==1 and pow(3,m-1,m)!=1
# Exclude all power exponents, not just squares.
for k in range(2,m.bit_length()):
    l,h=1,1<<((m.bit_length()+k-1)//k)
    while l+1<h:
        t=(l+h)//2
        if t**k<=m:l=t
        else:h=t
    assert l**k<m<h**k
print(588,len(str(m)),m.bit_length()-2,'power exponents excluded, at least 8 distinct primes')
