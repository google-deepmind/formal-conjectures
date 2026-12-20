"""Exact fixed-point certificate. The search used to guess the box is not trusted."""
from fractions import Fraction as Q
from itertools import combinations
S=10**13
data=[[1491273103, 15957949764], [3194400731057, 0], [5912523284650, 0],
 [8651283974722, 0], [S, 2359905781914], [7281903629686, 2347975231339],
 [4553961139622, 2354251285324], [1835838586029, 2354251285324],
 [0, 4358718022987], [2985631593621, 4855537534180],
 [5923341484659, 4702226516663], [8845990056441, 4820891614160],
 [S, 7281877446407], [7291718779141, 7050786457626],
 [4573617560716, 7061555986128], [0, 7076840576580], [0,S],
 [2291718779141, 8538420288290], [4583437558283,S],
 [7291718779141, 9768909011219], [S,S]]
p=[[Q(t,S) for t in xy] for xy in data]
d=Q(2718122553593,S)
rho=Q(1,10**11)
R=Q(1,10**8)
V=[i for i in range(21) if i not in (0,9)]
A=[]
res=[]
for i,j in combinations(range(21),2):
    v=[s-t for s,t in zip(p[i],p[j])]
    f=sum(u*u for u in v)-d*d
    if abs(f)<rho:
        assert i in V and j in V
        row=[Q(0)]*39
        for k in (0,1):
            row[2*V.index(i)+k]=2*v[k]
            row[2*V.index(j)+k]=-2*v[k]
        row[-1]=-2*d
        A.append(row)
        res.append(f)
    else:
        assert f>10*rho+9*rho*rho
assert len(A)==27
for i in range(21):
    for k,t in enumerate(p[i]):
        if t in (0,1):
            row=[Q(0)]*39
            row[2*V.index(i)+k]=1-2*t
            A.append(row)
            res.append(Q(0))
        else:
            assert rho<t<1-rho
assert len(A)==39
N=len(A)
B=[row+[Q(i==j) for j in range(N)] for i,row in enumerate(A)]
for j in range(N):
    i=next(i for i in range(j,N) if B[i][j])
    B[i],B[j]=B[j],B[i]
    B[j]=[x/B[j][j] for x in B[j]]
    for i in range(N):
        if i!=j and B[i][j]:
            B[i]=[x-B[i][j]*y for x,y in zip(B[i],B[j])]
T=[row[N:] for row in B]
assert max(sum(map(abs,row)) for row in T)<54
assert max(T[-1])<-Q(2,1000)
assert max(map(abs,res))<Q(1,10**13)
assert 54*(max(map(abs,res))+9*rho**2)<rho
assert 54*18*rho<1
assert 54**2*18*R/(1-54*18*R)<Q(2,1000)
assert Q('9.3580199585')<2+2/(d+rho)<2+2/(d-rho)<Q('9.3580199592')
# A packing using the rational centers alone.
assert min(sum((x-y)**2 for x,y in zip(a,b)) for a,b in combinations(p,2))>(d-rho)**2
print(610,'210 pairs, 27 active edges, 12 active sides, 39 variables, side < 9.3580199592')
