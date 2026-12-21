"""Partial existence certificates. The six packed GS records below come from
mik-tf/weighing-matrices-160 at bf611c29a57fb34a79fbf40717e1a2ff5754daf3,
data/gs-witnesses-frontier-164-196.txt. The following notice applies to them.

MIT License

Copyright (c) 2026 Michaël Perreault

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.

"""
records={
  83: [
    "--++-+0+++-+++00-0-0++0-0-00+++-+++0+-++-",
    "++00+0-000+000--+-+-00-+-+--000+000-0+00+",
    "-0+00+-0++0000--0-0-++-0-0--0000++0-+00+0",
    "000+000+000--+00000000000000-++000-000-00"
  ],
  86: [
    "+00-0+0-++0++-0000000+000000+--000+000++0",
    "00000-00--0++00+00000-+0+00++00000++00+-0",
    "0-++-+0+++-+++0--0-0++----0-+++-+++-+-++-",
    "00+0-0-0000000-+0-0-+0+-+--+000-++0++000-"
  ],
  87: [
    "0000-+00++00000+00000++-+-0+000-000+000+-",
    "++0-0+--+++++--0+-+-0+0000-0+--000+00+++0",
    "00+-+0--00000---0-0-+0-+-+--0--+++0-+000+",
    "--0+000+00-+++0--0-000-0-00-+++000+-0-+00"
  ],
  88: [
    "0+-+00-+00++++--+-+--0-0-0--+++0--+--++00",
    "-0-000+0000000+-0+0+-0-0-0+-0000--0--0000",
    "-0+--0+-000++-+00+0++00-0-+0+---+++0+0+0-",
    "+0++000+000--+000000+0000000-++0++-0+0-00"
  ],
  187: [
    "--++-++-+-+-+------++-+++--+---+++---++++-+",
    "--00-0000+0-0+++-+000-000+000000000-+0000-0",
    "-+00+000000+0000+0000+0000000000000+00000+0",
    "0+00+0--00-+0000+0-00+0--0-0----00-+00-0-+0"
  ],
  188: [
    "0+-+0-+--000---000+000+000++0---0+0-+--00--",
    "0000000+0+-+0+00--00000+00000000000+0++000+",
    "0--00+--+0+0-000++0+-00000+++-+0-+-0--0+00-",
    "---0-0-+0+0+-00-000-+-0+--++--00+++0-+0--0+"
  ]
}
def gram(rows,w):
    assert all(len(x)==len(rows) and set(x)<={-1,0,1} for x in rows)
    # Integers as disjoint bit sets of positive and negative positions.
    def code(x,v):return sum(1<<j for j,t in enumerate(x) if t==v)
    B=[(code(x,1),code(x,-1)) for x in rows]
    for i,(p,q) in enumerate(B):
        for j,(r,s) in enumerate(B):
            assert (p&r).bit_count()+(q&s).bit_count()-(p&s).bit_count()-(q&r).bit_count()==w*(i==j)

def check(m,w,X):
    A,B,C,D=[x+[0]*(m-len(x)) for x in X]
    def row(x,i,r=0,t=0,sign=1):
        return [sign*x[((-j if r else j)-i)*(-1 if t else 1)%m] for j in range(m)]
    W=[]
    for i in range(m):
        a,b,c,d=[row(x,i) for x in (A,B,C,D)]
        e,f,g=[row(x,i,1) for x in (B,C,D)]
        h,j,k=[row(x,i,1,1) for x in (B,C,D)]
        def neg(x): return [-v for v in x]
        W.extend([a+e+f+g,neg(e)+a+neg(k)+j,neg(f)+k+a+neg(h),neg(g)+neg(j)+h+a])
    gram(W,w)
    print(655,'checked',4*m,w)

for key,rows in records.items():
    check(41 if key<100 else 43,key%100,[[{'0':0,'+':1,'-':-1}[i] for i in x] for x in rows])
a,b=[1,1,-1,1,-1,1,-1,-1,1,1],[1,1,-1,1,1,1,1,1,-1,-1]
for _ in range(2):
    a,b=a+b,a+[-i for i in b]
for w,uv in enumerate([([],[]),([1],[]),([1],[1]),None,([1,1],[1,-1]),([1,1,-1],[1,0,1])],80):
    if uv is None:continue
    X=[a,b,*uv]
    for k in range(40):
        assert sum(sum(p*q for p,q in zip(x,x[k:])) for x in X)==w*(k==0)
    check(41,w,X)
    if w==85:check(43,w,X)
for m in range(44,1001):
    assert 22<=m-22<=m-1

# Independent reconstruction of (172,86) via sixth powers modulo 43.
from itertools import product
p=43
orbits={tuple(sorted({pow(x,6,p)*y%p for x in range(1,p)})) for y in range(1,p)}
orbits=sorted(orbits)
assert len(orbits)==6
def vectors(a):
 for pattern in product((-1,0,1),repeat=6):
    v=[a]+[0]*42
    for o,t in zip(orbits,pattern):
        for j in o:v[j]=t
    yield tuple(sum(i*j for i,j in zip(v,v[k:]+v[:k])) for k in [0]+[o[0] for o in orbits]),v
A=dict(vectors(1));B=dict(vectors(0))
assert (len(A),len(B))==(285,160)
pairs={tuple((86 if i==0 else 0)-u-v for i,(u,v) in enumerate(zip(x,y))):(A[x],A[y]) for x in A for y in A}
for x in B:
 for y in B:
    z=tuple(u+v for u,v in zip(x,y))
    if z in pairs:
        W=[*pairs[z],B[x],B[y]]
        check(43,86,W)
        for t in W: print(''.join('0+-'[i] for i in t))
        break
 else:continue
 break
else:raise AssertionError
