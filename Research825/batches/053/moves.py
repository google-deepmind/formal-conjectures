"""ID 318. Rank two. Letter case distinguishes inverses."""

def inv(word):
    return word[::-1].swapcase()

def reduced(word):
    s=[]
    for a in word:
        if s and s[-1]==a.swapcase():
            s.pop()
        else:
            s.append(a)
    return ''.join(s)

def cyclic(word):
    w=reduced(word)
    while w and w[0]==w[-1].swapcase():
        w=w[1:-1]
    assert w
    return min(a[j:]+a[:j] for a in (w,inv(w)) for j in range(len(a)))

def verify(m,certificate):
    pair=sorted([cyclic('xyxYXY'),cyclic('x'*m+'Y'*(m+1))])
    for u,v in certificate:
        assert sorted([cyclic(u),cyclic(v)])==pair
        pair=sorted([cyclic(u+v),cyclic(v)])
    assert pair==['X','Y']

verify(1,[('yxYXYx','Xyy'),('YYx','yyxYX'),('xYXyy','YYxyyxYX'),('yyxYXYYx','X')])
verify(2,[('yxYXYx','XyyyX'),('xYYYx','XyyXyxY'),('xYXyyXy','yXYxyX'),
          ('xYYxY','yXYxyX'),('xYY','yXYxyX'),('XyxYxY','y')])
print('318 positive multiplication certificates',4,6)

def mult(u,v):
    a,b,c,d=u
    e,f,g,h=v
    return (a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h)

def matrix(word):
    M=(1,0,0,1)
    for letter in word:
        M=mult(M,{'x':(1,1,0,1),'y':(1,0,-1,1),
                  'X':(1,-1,0,1),'Y':(1,0,1,1)}[letter])
    return M

assert matrix('xyxYXY')==(1,0,0,1)
for m in range(1,101):
    a,b,c,d=matrix('x'*m+'Y'*(m+1))
    assert a+d==2+m*(m+1)

# Signed row paths modulo free changes of sign/order. Retain the numbers of
# factors conjugate to S or its inverse in each expanded word.
def paths(depth,x=(1,0),y=(0,1),e=0,f=1):
    if depth==0:
        yield x,y,e,f
        return
    for s in (-1,1):
        a,b=x
        c,d=y
        yield from paths(depth-1,(a+s*c,b+s*d),y,e+f,f)
        yield from paths(depth-1,x,(c+s*a,d+s*b),e,e+f)

for m in range(1,8):
    counts=[]
    for depth in range(m+3):
        targets=left=0
        for (a,b),(c,d),e,f in paths(depth):
            if abs(b)==abs(d)==1 and sorted((-a*b,-c*d))==[m,m+1]:
                targets+=1
                left+=min(e,f)>1
        counts.append((targets,left))
    assert counts==[(0,0)]*(m+1)+[(1,0),(m+1,m-1)]
    print('318 m, (targets,survivors) at m+1 and m+2',m,*counts[-2:])
