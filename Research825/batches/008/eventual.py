"""ID 041. Integer interval certificate for a range of impossible parent sizes."""
def exclude(k, lo, hi):
    # Return leaf counts by test. t=m-k. Use only endpoints in a box.
    a,b=lo-k,hi-k
    L=4*k*k*a*a*(a*k-3*hi-3)
    R=9*hi**3*(b*(3*hi+2*k)+3)
    if L>R:
        return (1,0,0)
    for d in (1,500):
        # Cover k^2+1 sites with h+r-1 sites, h=d*k^2, r=(d+1)*k^2.
        if (d+1)*k*k >= lo*(lo-1):
            continue
        p=k*(lo-1)-(d+1)*k*k
        if p>0 and d*p*p>hi*(d+1)*(lo-1)**2:
            return (0,1,0) if d==1 else (0,0,1)
    if lo==hi:
        raise AssertionError((k,lo))
    mid=(lo+hi)//2
    return tuple(x+y for x,y in zip(exclude(k,lo,mid),exclude(k,mid+1,hi)))

for k in (492116,492117,492118):
    lo,hi=k+2400,(k-1100)**2
    assert 4*k*(lo-k)>3*lo+3
    print("marks, parent interval, counts",k,lo,hi,exclude(k,lo,hi))
