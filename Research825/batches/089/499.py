"""Recognition of predecessors of overflow palindromes. Python 3."""
def step(s):
    return str(int(s)+int(s[::-1]))
def accepts(s):
    a=b=0
    m=len(s)//2
    if not m:
        return False
    for j in range(m):
        u=int(s[j])+int(s[-j-1])
        choices=[((u+a)//10,f) for f in (0,1)
                 if (u+f)//10==b and (u+a)%10+(u+f)%10 in ((11,) if j==0 else (0,11))]
        if not choices:
            return False
        assert len(choices)==1
        a,b=choices[0]
    return a==b if len(s)%2==0 else 2*int(s[m])+a==10*b
cnt=0
for n in range(1,100000):
    t=step(str(n))
    w=step(t)
    ok=len(w)>len(t) and w==w[::-1]
    assert accepts(str(n))==ok
    cnt+=ok
print("499 two-step overflows 1..99999",cnt)
s="196"
growth=0
special=[]
for k in range(3000):
    assert s!=s[::-1] and not accepts(s)
    assert int(s)%9 == 196*pow(2,k,9)%9
    if k>=3:
        assert int(s)%11==0
    t=step(s)
    growth+=len(t)>len(s)
    if int(s[0])+int(s[-1])==5:
        special.append(k)
    s=t
assert s!=s[::-1]
print("499 checked through index 3000, digits",len(s),"growth",growth,"outer sum five",len(special))
