"""ID 309. Exact skew-polynomial check in characteristic p, Python 3."""
from math import comb

# Sparse normal form s^a z^i Y^j. Keep t = Y^p implicit in j.
# z^p = z+s,  Y z = (z+1) Y.
def test(p):
    def plus(*terms):
        out = {}
        for scale, poly in terms:
            for k, v in poly.items():
                out[k] = (out.get(k, 0) + scale*v) % p
        return {k:v for k,v in out.items() if v}
    def mul(f,g):
        out = {}
        def add(a,i,j,c):
            if i >= p:
                add(a+1,i-p,j,c)
                add(a,i-p+1,j,c)
            else:
                k = (a,i,j)
                out[k] = (out.get(k,0)+c) % p
        for (a,i,j),c in f.items():
            for (b,h,k),d in g.items():
                for r in range(h+1):
                    add(a+b,i+r,j+k,c*d*comb(h,r)*pow(j,h-r,p))
        return {k:v for k,v in out.items() if v}
    one,z,y = {(0,0,0):1},{(0,1,0):1},{(0,0,1):1}
    def power(f,n):
        out = one
        for _ in range(n):
            out = mul(out,f)
        return out
    t = power(y,p)
    B = plus((1,y),(1,mul(y,y)))
    assert power(B,p) == plus((1,t),(1,mul(t,t)))
    den = plus((1,one),(2,t))
    num = mul(mul(z,plus((1,one),(1,y))),power(plus((1,one),(2,y)),p-1))
    assert plus((1,mul(B,num)),(-1,mul(num,B))) == mul(B,den)
    c = plus((1,power(num,p)),(-1,mul(num,power(den,p-1))))
    assert c and all(i==0 and j%p==0 for a,i,j in c)
    # Verify the predicted central polynomial independently.
    assert c == mul({(1,0,0):1},mul(plus((1,one),(1,t)),power(den,p-1)))
    print("p", p, "numerator terms", len(num), "central terms", len(c))

if __name__ == "__main__":
    for p in (5,7,11,13):
        test(p)
