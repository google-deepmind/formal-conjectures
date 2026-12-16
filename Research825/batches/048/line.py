"""ID 291. Exact weighted contour residues in a Gaussian-integer polynomial model."""
from itertools import product

def times(z,w):
    a,b=z
    c,d=w
    return (a*c-b*d,a*d+b*c)

def test(mult, step=1):
    # Imaginary coordinates can be divided by four by rescaling all roots.
    roots=((-step,0),(0,0),(step,0),(0,1),(0,-1),(2,1),(2,-1))
    e=list(mult[:3])+[mult[3]]*2+[mult[4]]*2
    n=sum(e)
    moments=[0]*(2*n)
    for (a,b),m in zip(roots,e):
        if m!=1 or b<0:
            continue
        der=(1,0)
        for (c,d),freq in zip(roots,e):
            if (a,b)!=(c,d):
                for _ in range(freq):
                    der=times(der,(a-c,b-d))
        u=times(der,der)
        for j in range(len(moments)):
            moments[j]+=(2 if b else 1)*u[0]
            u=times(u,(a,b))
    h=[moments[j:j+n] for j in range(n)]
    if step==2:
        assert all(h[j][j]==800*4**j-200*(-1)**j>0 for j in range(n))
    # Newton identities for det(I-t H).
    powers=[h]
    traces=[n]
    coeff=[1]
    for k in range(1,n+1):
        a=powers[0]
        traces.append(sum(a[j][j] for j in range(n)))
        c=-sum(coeff[k-i]*traces[i] for i in range(1,k+1))
        assert c%k==0
        coeff.append(c//k)
        if k<n:
            powers[0]=[[sum(x*y for x,y in zip(row,col)) for col in h] for row in a]
    def variations(poly):
        nz=[c for c in poly if c]
        return sum(a*b<0 for a,b in zip(nz,nz[1:]))
    pos=variations(coeff)
    neg=variations([(-1)**i*c for i,c in enumerate(coeff)])
    assert neg==sum(v==1 for v in mult[3:])
    assert pos-neg==sum(v==1 for v in mult[:3])
    assert n-pos <= n-(pos-neg) <= 2*(n-pos)
    return (n,pos,neg)

if __name__=='__main__':
    cases=[test(u) for u in product(range(3),repeat=5)]
    print('291 patterns / max order / nonempty positive definite',len(cases),
          max(n for n,_,_ in cases),sum(n==p and n>0 for n,p,_ in cases))
    # F=(z^2-4)(z^2+1). Every diagonal entry is positive.
    print('291 mixed signature',test((1,0,1,1,0),2))
