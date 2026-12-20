"""Exact determinant index for intersecting ramified branches."""
def det(m):
    # Sparse expansion along the first row
    if not m:return 1
    return sum((-1)**i*v*det([r[:i]+r[i+1:] for r in m[1:]]) for i,v in enumerate(m[0]) if v)
tested=0
for p in (2,3,5,7,11):
    for a in range(1,13):
        for b in range(a+1,a+25):
            d=a+1
            m=[[0]*d for _ in range(d)]
            for j in range(d):
                k,i=divmod(j+b,d)
                m[i][j]=p**k
            z=abs(det(m))
            assert z==p**b
            tested+=1
print(590,tested,'ramified tangencies')
