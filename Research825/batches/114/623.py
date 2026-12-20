"""Independent exact inversion on a complete interval of target sums."""
from math import isqrt, comb
limit=200000
direct={}
for a in range(1,13):
    for b in range(a,13):
        x=a**5+b**5
        if x<=limit: direct.setdefault(x,set()).add((a,b))
assert 12**5>limit
recovered={}
# s^5 <= 16*x, and s | x.
s=2
trials=0
while s**5<=16*limit:
    for x in range(s,min(s**5,limit+1),s):
        if s**5>16*x or (x-s)%30: continue
        trials+=1
        t=s**4+4*(x//s)
        r=isqrt(t//5)
        if 5*r*r!=t or 2*r<s*s: continue
        d=isqrt(2*r-s*s)
        if d*d!=2*r-s*s or (s-d)%2 or s<=d: continue
        a,b=(s-d)//2,(s+d)//2
        assert 0<a<=b and a**5+b**5==x
        recovered.setdefault(x,set()).add((a,b))
    s+=1
assert recovered==direct and max(map(len,direct.values()))==1
print(623,len(direct),'represented targets through',limit,'after',trials,'tests')
# Test that two supports for distinct sums of bases are incomparable
# and leave a common omitted prime under the primitive conditions.
for r in range(9):
    supports=range(2**r)
    count=sum(1 for A in supports for B in range(A+1,2**r)
              if A & ~B and B & ~A and A|B!=2**r-1)
    assert (count==0)==(r<3)
    print(623,'r',r,'pair candidates',count,'Sperner upper bound',comb(r,r//2))
