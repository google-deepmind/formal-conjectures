"""ID 478. Exhaust the L1 ball of signed multiplicity vectors by exact residual bounds."""

B=27

def allowed(x,y,r,b):
    # x > y > 0, target r >= 0. Remaining b-|t| terms cost at most y each.
    lower=(r-b*y+x-y-1)//(x-y) if r>b*y else -((b*y-r)//(x+y))
    upper=(r+b*y)//(x+y)
    return range(lower,upper+1)

def check(k):
    p=[a**k for a in range(B+1)]
    count=0
    def search(a,r,b):
        nonlocal count
        count+=1
        assert abs(r)<=b*p[a]
        if a==1:
            raise RuntimeError("collision",k,r,b)
        r=abs(r)
        x,y=p[a],p[a-1]
        for t in allowed(x,y,r,b):
            search(a-1,r-t*x,b-abs(t))
    for j in range(2,B+1):
        for t in range(1,(k-1)*p[j-1]//(p[j]+p[j-1])+1):
            search(j-1,t*p[j],k-1-t)
    return count

for x in range(2,30):
    for y in range(1,x):
        for b in range(9):
            for r in range(b*x+1):
                assert list(allowed(x,y,r,b))==[t for t in range(-b,b+1)
                    if abs(r-t*x)<=(b-abs(t))*y]
K=3
while K<B+1 or B**K <= (K-2)*(B-1)**K:
    K+=1
stats=[check(k) for k in range(3,K)]
print("478 normalized height",B,"tail starts",K,"nodes",sum(stats),
      "peak",max(stats),"at k",stats.index(max(stats))+3)
assert 27**5+84**5+110**5+133**5==144**5
