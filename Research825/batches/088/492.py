"""ID 492. Exact finite covers and matching periodic lower bounds."""
from fractions import Fraction as F

def cut(p,M,c):
 bad=[]
 for m in range(1,M+1):
  if m%p:
   for j in range(m+1):bad.append((F(j,m)-c/m**2,F(j,m)+c/m**2))
 t=F(0);A=[]
 for l,r in sorted(bad):
  if t<l:A.append((t,l))
  t=max(t,r)
 return A
def meet(A,B):
 X=[];j=0
 for a,b in A:
  while j<len(B) and B[j][1]<=a:j+=1
  i=j
  while i<len(B) and B[i][0]<b:
   X.append((max(a,B[i][0]),min(b,B[i][1])))
   i+=1
 return X
# p, first cap, final cap, sharp value, periodic witness, first empty index
cases=[
 (2,1,2,F(1,3),F(1,3),1),
 (2,3,4,F(1,5),F(1,5),4),
 (2,5,16,F(3,17),F(3,17),6),
 (2,17,32,F(5,33),F(5,33),10),
 (2,33,64,F(7,65),F(7,65),22),
 (3,1,1,F(1,2),F(1,2),0),
 (3,2,3,F(1,4),F(1,4),2),
 (3,4,4,F(1,5),F(1,5),4),
 (3,5,25,F(5,26),F(5,26),4),
 (3,26,27,F(1,7),F(5,28),8),
 (3,28,28,F(3892,29525),F(4066,29525),23),
 (3,29,60,F(8,61),F(8,61),19)]
for p,lo,hi,c,y,k in cases:
    assert y.denominator%p
    x=y
    vals=[]
    while True:
        vals.extend(m*abs(m*x-round(m*x)) for m in range(1,hi+1) if m%p)
        x=(p*x)%1
        if x==y:break
    assert min(vals)==c
    if (p,lo)==(3,28):
        assert len(vals)==20*(hi-hi//p)
    A=cut(p,lo,c)
    for j in range(k):
        assert A and all(F(0)<=a<b<=F(1) for a,b in A)
        assert all(A[i][1]<=A[i+1][0] for i in range(len(A)-1))
        A=meet(A,[((a+i)/p,(b+i)/p) for i in range(p) for a,b in A])
    assert not A
    print("492",p,lo,hi,c,y,k)
