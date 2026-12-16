"""ID 225. Exact arithmetic test for a translated Casas-Alvero trinomial."""
from math import comb

def test(limit):
    total = integral = 0
    for n in range(3, limit + 1):
        for m in range(2, n):
            A = comb(n, m)
            for k in range(1, m):
                total += 1
                B, C = comb(n, k), comb(m, k)
                # Independent check of the binomial tail inequality in the proof.
                if k >= 2 and 2*C > B + 1:
                    assert m - k > n - m
                s, sr = divmod(A*(C-1), B-1)
                t, tr = divmod((A-1)*(B-1), A*(B-C))
                if sr or tr:
                    continue
                integral += 1
                assert s*t == A*t - (A-1)
                assert s**(m-k) != t**(n-m)
    assert total == comb(limit, 3)
    print("225 degrees through, supports, integral pairs", limit, total, integral)

test(120)

# Compare the resultant criterion and polynomial gcd over every small prime.
from math import gcd

def has_common_root(f, g, p):
    def trim(h):
        while h and not h[-1]:
            h.pop()
        return h
    while g:
        while len(f) >= len(g):
            q = f[-1]*pow(g[-1], -1, p) % p
            for i, a in enumerate(reversed(g), 1):
                f[-i] = (f[-i]-q*a) % p
            trim(f)
        f, g = g, f
    return len(f) > 1

tests = hits = 0
for n in range(3, 25):
    for m in range(2, n):
        for k in range(1, m):
            A, B, C = comb(n, m), comb(n, k), comb(m, k)
            a, b = n-m, m-k
            d = gcd(a, b)
            D = (A*(C-1))**(b//d) * (A*(B-C))**(a//d)
            D -= (B-1)**(b//d)*((A-1)*(B-1))**(a//d)
            assert D
            for p in (29, 31, 37, 41, 43, 47, 53, 59, 61):
                if A*(A-1)*(B-1)*(B-C)*(C-1) % p == 0:
                    continue
                f = [0]*(a+b+1)
                g = f.copy()
                f[a+b], f[b], f[0] = 1, -A%p, (A-1)%p
                g[a+b], g[b], g[0] = B%p, (-A*C)%p, (A-1)%p
                assert has_common_root(f,g,p) == (D % p == 0)
                tests += 1
                hits += int(D % p == 0)
print("225 finite characteristic tests, common factors", tests, hits)

# Degree 24, three nonleading terms. Each univariate resultant
# is reconstructed modulo a prime by Newton interpolation.
from itertools import combinations
from math import comb

p=1009

def trim(a):
    while a and not a[-1]:
        a.pop()
    return a

def rem(f, g):
    f=f[:]
    inv=pow(g[-1], -1, p)
    while len(f)>=len(g):
        q=f[-1]*inv%p
        d=len(f)-len(g)
        for i,v in enumerate(g):
            f[d+i]=(f[d+i]-q*v)%p
        trim(f)
    return f

def res(f,g):
    s=1
    while len(g)>1:
        h=rem(f,g)
        if not h:
            return 0
        if not (len(f)%2 or len(g)%2):
            s=-s
        s=s*pow(g[-1],len(f)-len(h),p)%p
        f,g=g,h
    return s*pow(g[0],len(f)-1,p)%p

def interp(values):
    q=[]
    for i in reversed(range(len(values))):
        for j in range(len(q)-1, -1, -1):
            if j==len(q)-1:
                q.append(q[j])
            q[j]=((q[j-1] if j else 0)-i*q[j])%p
        if q: q[0]=(q[0]+values[i])%p
        else: q=[values[i]]
    return trim(q)

def polynomial(n,h,m,l,j):
    A=comb(n,h)
    values=[]
    factorial=1
    for x in range(n-l+n-j+1):
        f=[0]*(n-l+1)
        f[n-l],f[h-l],f[m-l],f[0]=1,-A%p,x,(A-1-x)%p
        g=[0]*(n-j+1)
        g[n-j],g[h-j]=comb(n,j)%p, -A*comb(h,j)%p
        g[m-j]=x*comb(m,j)%p
        if j==l: g[0]=(A-1-x)%p
        y=res(f,g)
        # Newton coefficients at successive nodes.
        prod=1
        for i,v in enumerate(values):
            y=(y-prod*v)%p
            prod=prod*(x-i)%p
        values.append(y*pow(prod,-1,p)%p)
    return interp(values)

def check(n,h,m,l):
    f,g=[polynomial(n,h,m,l,j) for j in (m,l)]
    assert len(f)==n-l+1
    while g: f,g=g,rem(f,g)
    return len(f)==1

if __name__=='__main__':
    fail=[]
    retries=0
    for l,m,h in combinations(range(1,24),3):
        if not check(24,h,m,l):
            retries+=1
            p=10007
            if not check(24,h,m,l): fail.append((h,m,l))
            p=1009
    assert not fail
    print("225 four-term supports at degree 24, exclusions at 1009 and 10007", 1771, 1771-retries, retries)
