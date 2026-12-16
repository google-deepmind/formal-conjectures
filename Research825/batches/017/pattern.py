"""ID 088. Square differences, exact independence numbers and weighted progression tests."""
from math import isqrt
from functools import lru_cache


@lru_cache(None)
def maximum(n):
    """Vertex deletion maximum independent set, memoized after right alignment."""
    shifts = [i*i for i in range(1, isqrt(n-1)+1)]
    conflicts = sum(1 << d for d in shifts)

    @lru_cache(None)
    def rec(m):
        if not m:
            return 0
        if not m & 1:
            return rec(m // (m & -m))
        return max(rec(m-1), 1+rec(m & ~(1|conflicts)))
    return rec((1 << n)-1)


def check(n,mask,m,q):
    # The number of positions with both x and x+d present.
    def reps(d):
        return (mask & (mask >> d)).bit_count()

    k = mask.bit_count()
    cap = maximum(m)
    R = isqrt(m-1)
    starts = n+(m-1)*q*q
    weight = sum((m-r*r)*reps((r*q)**2) for r in range(1,R+1))
    for t in (1,2,3,4):
        assert 2*weight >= 2*t*m*k-t*(t+1)*starts*cap
    bound = m*k-starts*cap
    counts = [reps((r*q)**2) for r in range(1,R+1)]
    assert max(counts)*m*R >= bound
    if n<=12:
        direct = 0
        for start in range(-(m-1)*q*q,n):
            selected = [j for j in range(m) if 0<=start+j*q*q<n and
                        mask>>(start+j*q*q)&1]
            direct += sum(isqrt(v-u)**2==v-u for u in selected for v in selected if v>u)
        assert direct==weight
    return bound, max(counts)


def prime(p):
    return p>=2 and all(p%d for d in range(2,isqrt(p)+1))


def experiments():
    trials=0
    for n in range(2,14):
        masks = range(1<<n)
        best=max(mask.bit_count() for mask in masks if not any(
            mask & (mask >> (h*h)) for h in range(1,isqrt(n-1)+1)))
        assert best==maximum(n)
        for mask in masks:
            for m in {2,n}:
                for q in range(1,isqrt(n//m)+1):
                    check(n,mask,m,q)
                    trials+=1
    print('088 exhaustive (N,A,M,q) cases',trials)
    print('088 M, s(M)',[(m,maximum(m)) for m in (8,16,24,32,40,48,56,64)])
    m=64
    R=isqrt(m-1)
    for Q in (5,40,128):
        n=m*Q**2
        # A periodic example of density near 3/4, using exact integer arithmetic.
        mask=((1<<(16*(n//16)))-1)//65535*0x7BDE
        rough=[q for q in range(1,Q+1) if all(q%p for p in range(2,R+1))]
        classes=[{q*r for r in range(1,R+1)} for q in rough]
        assert len(set.union(*classes))==len(rough)*R
        steps=rough if Q>R*R else [p for p in range(2,Q+1) if p*2>Q and prime(p)]
        bounds=[check(n,mask,m,q) for q in steps]
        guaranteed=(min(b for b,_ in bounds)+m*R-1)//(m*R)
        assert guaranteed>0
        roots=sum((mask & (mask>>(h*h))).bit_count()>=guaranteed for h in range(1,isqrt(n-1)+1))
        if Q>R*R:
            assert roots>=len(steps)
        else:
            assert roots*max(sum(h%p==0 for p in steps) for h in range(1,R*Q+1))>=len(steps)
        print('088 N, size, steps, guaranteed multiplicity, qualifying roots',n,mask.bit_count(),len(steps),guaranteed,roots)


if __name__=='__main__':
    experiments()
