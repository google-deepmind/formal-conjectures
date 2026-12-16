"""323. Primitive-root power filter vs order tests, including nonunits."""
from fractions import Fraction as F
from math import gcd,prod

limit=100000
fac=[[] for _ in range(limit+1)]
for q in range(2,limit+1):
    if not fac[q]:
        for n in range(q,limit+1,q):
            fac[n].append(q)
ps=[q for q in range(2,limit+1) if fac[q]==[q]]

def primitive(t,p):
    return t%p!=0 and all(pow(t,(p-1)//q,p)!=1 for q in fac[p-1])

exps=(1,3,9,5,15,45,105,1155)
for b in (2,3,6,12,18,28,75):
    counts=[0]*len(exps)
    for p in ps:
        base=primitive(b,p)
        for i,m in enumerate(exps):
            a=pow(b,m,p)
            test=primitive(a,p)
            assert test==(base and gcd(m,p-1)==1)
            counts[i]+=test
    assert counts[1]==counts[2] and counts[4]==counts[5]
    print('323 base',b,'counts',counts)
print('323 powers and trials',exps,len(ps)*len(exps)*7)

# Enumerate affine Frobenius coordinates (multiplier, translation)
# after deleting the identity. Check the filter q does not divide p-1.
def correction(q):
    den=q*(q-1)-1
    count=sum(1 for u in range(1,q) for v in range(q) if (u,v)!=(1,0) and u!=1)
    c=F(q*(q-2),den)
    assert c==F(count,den)
    return c

table={q:correction(q) for q in ps if 2<q<=199}
print('323 local checks',len(table),'corrections',
      [str(prod((table[q] for q in fac[m]),start=F(1))) for m in exps])
assert primitive(2,3) and not primitive(2**3,7) and primitive(3,7) and not primitive(3**3,7)
