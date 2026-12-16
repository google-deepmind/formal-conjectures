"""Exact rational and directed integer bounds for Green 46. Run with Python 3.10+."""
from collections import defaultdict
from fractions import Fraction as Q
from math import comb, factorial
from functools import lru_cache


@lru_cache(None)
def kernel(k, e):
    """Integral from y to 2 of x^k log(2/x)^e dx, as (power,log-power,coefficient)."""
    if k == -1:
        return [(0,e+1,Q(1,e+1))]
    a = k+1
    terms = [(a,e,Q(-1,a))]
    if not e:
        return terms + [(0,0,Q(2)**a/a)]
    return terms + [(b,l,c*e/a) for b,l,c in kernel(k,e-1)]


def moments(weights):
    # Integrate all moments 0..3 of the running linear form.
    # Initial constant is the first entry. Last variable carries an extra 1/x.
    table = {(r,0,0):Q(weights[0])**r for r in range(4)}
    for i,w in enumerate(weights[1:], 1):
        nxt = defaultdict(Q)
        for (r,k,e),c in table.items():
            for j in range(4-r):
                scale = c*comb(r+j,j)*w**j
                if scale:
                    for b,l,v in kernel(k+j-1-(i==len(weights)-1), e):
                        nxt[r+j,b,l] += scale*v
        table = {k:v for k,v in nxt.items() if v}
    return table


def loss_upper(m,lo,hi):
    ans = defaultdict(Q)
    small = [0]+[1]*(m-3)+[2,0,0] if m>=3 else [2*(m==2)]+[0]*m
    for sign,form in ((1,[0]+[1]*(m-1)+[2]),(-1,small)):
        for (r,_,e),v in moments(form).items():
            if r==3:
                ans[e] += sign*v/12
            if r==1 and m%2==0:
                ans[e] -= sign*v
    return sum(c*(hi if c>0 else lo)**e for e,c in ans.items())


def integral():
    lo = 2*sum(Q(1,(2*j+1)*3**(2*j+1)) for j in range(16))
    hi = lo + Q(9,4*33*3**33)
    assert hi < Q(7,10)
    losses = [loss_upper(m,lo,hi) for m in range(1,13)]
    assert losses[0]==1
    tail = 2*14**2*hi**13/factorial(13)*Q(10,9)
    return Q(8,3)-sum(losses)-tail


def gamma_bound():
    # gamma < H_256 - log(256.5), by convexity of 1/x on midpoint cells.
    h = sum(Q(1,j) for j in range(1,257))
    upper_exp = sum(h**j/factorial(j) for j in range(41))+2*h**41/factorial(41)
    assert h < 7 and upper_exp/Q(513,2) < Q(178108,100000)
    return Q(178108,100000)


def mass(n):
    unit = 10**14
    lo_e,hi_e = [0]*(2*n)+[2*unit],[0]*(2*n)+[2*unit]
    lo_o,hi_o = [0]*n+[unit]*(2*n+1),[0]*n+[unit]*(2*n+1)

    def advance(i,lo,hi,opp_lo,opp_hi):
        # Integrate the decreasing nonnegative opposite weight times s/(s-1)^2.
        lo.append(max(0,lo[-1]+(-(i-1)*opp_hi[i-1-n]//(i-1-n)**2)))
        hi.append(hi[-1]-i*opp_lo[i-n]//(i-n)**2)
        assert 0<=lo[-1]<=hi[-1]

    total = 0
    for i in range(n+1, 8*n+1):
        if i>2*n:
            advance(i,lo_e,hi_e,lo_o,hi_o)
        if i>3*n:
            advance(i,lo_o,hi_o,lo_e,hi_e)
        # Upper log(1+n/i) by twice atanh(n/(2i+n)), rounding up.
        d = 2*i+n
        power = -(-n*unit//d)
        g = 0
        for j in range(12):
            g -= (-2*power)//(2*j+1)
            power = -(-power*n*n//(d*d))
        g += power  # 2/(25*(1-1/9)) < 1
        de = unit*n//i-g
        do = de+g*n*n//(i*i)
        assert do>=de>=0
        total += lo_o[i]*do
        if i>2*n:
            total += lo_e[i]*de
    return 2*gamma_bound()*(2-Q(total,n*unit**2))


if __name__ == '__main__':
    I = integral()
    M = mass(32768)
    assert I > Q(35934,100000)
    print("073 I lower, Mg upper, Q lower (scaled by 10^8)",
          I*10**8//1, -(-M*10**8//1), (2*I/M-Q(1,100))*10**8//1)


def matching(S,primes):
    # Enumerate vertex-disjoint edges, with and without repeated labels.
    edges = [(i,j,p) for i in S for j in S if i<j for p in primes if (j-i)%p==0]
    best = [0,0]
    def visit(k,used,labels,count):
        best[0]=max(best[0],count)
        if len(labels)==count:
            best[1]=max(best[1],count)
        for t in range(k,len(edges)):
            i,j,p = edges[t]
            if i not in used and j not in used:
                visit(t+1,used|{i,j},labels|{p},count+1)
    visit(0,set(),set(),0)
    return best


def study():
    from math import prod
    small = 2,3,5,7
    big = 11,13,17,19,23,29,31
    total=0
    trap=None
    for end in range(1,len(big)+1):
        primes=big[:end]
        def deficit(y):
            nonlocal total,trap
            best=y
            for shift in range(prod(small)):
                S=[j for j in range(1,y+1) if all((shift+j)%p for p in small)]
                a,b=matching(S,primes)
                d=max(0,len(S)-b-end)
                if a>b and d and len(S)-a<=end and trap is None:
                    trap=(primes[-1],y,shift,len(S),a,b)
                total+=1
                best=min(best,d)
            return best
        m=1
        while m<=65 and deficit(m)==0:
            m+=1
        assert m<=65
        print("072 x, Y(x)",primes[-1],m-1)
    print("072 profiles, trap (x,y,shift,size,plain,rainbow)",total,trap)

if __name__ == '__main__':
    assert M < Q(456470,100000)
    assert 2*I/M-Q(1,100)>Q(14744,100000)
    study()
