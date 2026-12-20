"""One finite instance of the nested pixel criterion, integer intervals."""
from itertools import product

def sq(a,b):
    return (0 if a<=0<=b else min(a*a,b*b), max(a*a,b*b))

def keep(x,y,n):
    h=2**n
    den=h
    a=b=c=d=0
    for _ in range(n):
        low,high=sq(a,b)
        lo,hi=sq(c,d)
        v=(a*c,a*d,b*c,b*d)
        den*=den
        q=den//h
        a,b=low-hi+x*q,high-lo+(x+1)*q
        c,d=2*min(v)+y*q,2*max(v)+(y+1)*q
        if sq(a,b)[0]+sq(c,d)[0]>4*den*den:
            return False
    return True

def grid(n):
    w=2**(n+1)
    return {(x,y) for x,y in product(range(-w,w),repeat=2) if keep(x,y,n)}

def parent(u):
    return (u[0]//2,u[1]//2)

def test(n,l,k):
    coarse=grid(n)
    fine=grid(n+1)
    assert set(map(parent,fine))<=coarse
    h=2**(n+1-l)
    r=2**(n-k)
    pairs=detours=0
    for x,y in sorted(fine):
        p,q=parent((x,y))
        targets={parent((i,j)) for i in range(x-h,x+h+1)
                 for j in range(y-h,y+h+1) if (i,j) in fine}
        pairs+=len(targets)
        seen={(p,q)}
        todo=[(p,q)]
        while todo and not targets<=seen:
            a,b=todo.pop(0)
            for i,j in product(range(a-1,a+2),range(b-1,b+2)):
                if (i,j) in coarse and (i,j) not in seen and max(abs(i-p),abs(j-q))<=r:
                    seen.add((i,j))
                    todo.append((i,j))
        detours+=len(targets-seen)
    print("503 n,l,k",n,l,k,"pixel counts",len(coarse),len(fine),"tests",pairs,"unjoined",detours)
    assert not detours

test(4,4,1)
test(5,4,1)
