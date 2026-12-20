"""Local signature audit and rational chart checks in dimension four."""
from hashlib import sha256
from pathlib import Path
from itertools import product

# Exact UTF-8 fragments from CBirkbeck/resolutionOfSingularities
# 35194a3ea0eb25d45fab281b61c0c5dab68ecfb7. Exclude trailing newlines.
p = Path(__file__).resolve().parents[2] / 'catalog/Wikipedia/566.md'
t = p.read_text().split(chr(96)*3+'lean'+'\n')[1].split('\n'+chr(96)*3)[0]
assert sha256(t.encode()).hexdigest() == '452c42cf49df721578a176a91f436b11aa8f769ccbce11da1716d9686aab9221'
for p in (2,3,5,7,11,13):
    R=range(p)
    # x1-chart, representative by symmetry. Z^p = t H.
    singular=0
    for u in product(R,repeat=3):
        h=(1+sum(pow(i,p+1,p) for i in u))%p
        for t in R:
            z=t*h%p
            assert (pow(z,p,p)-t*h)%p==0
            assert (pow(t*z,p,p)-t**(p+1)*h)%p==0
            bad=(not h and all(t*i%p==0 for i in u))
            assert bad==(t==z==h==0)
            singular+=bad
    # z-chart, 1=z sum u_i^(p+1). The z derivative is nonzero.
    good=0
    for u in product(R,repeat=4):
        h=sum(pow(i,p+1,p) for i in u)%p
        if h:
            z=pow(h,-1,p)
            assert z*h%p==1
            good+=1
    m=p
    steps=1
    while m>=2:
        for a,b,w in product(R,repeat=3):
            if (a*b-w**(m-2))%p==0:
                assert ((w*a)*(w*b)-w**m)%p==0
                bad=(a==b==0 and (m==2 or (m-2)*w**(m-3)%p==0))
                assert bad==(m>=4 and a==b==w==0)
        for u,w in product(R,repeat=2):
            v=u**(m-2)*w**m%p
            assert (u*(u*v)-(u*w)**m)%p==0
        m-=2
        steps+=1
    print(566,'p, singular chart points, smooth z-chart points, blowups',p,singular,good,steps)
