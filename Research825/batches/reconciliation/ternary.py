"""720. Lift discrete exponents, instead of scanning the whole multiplicative period."""
def good(x):
    while x:
        if x%3==2: return False
        x//=3
    return True

S=[0]
m,P=3,2
for k in range(1,21):
    assert pow(2,P,m)==1 and pow(2,P,3*m)!=1
    assert len(S)==1<<(k-1)
    if k<=10:
        assert set(S)=={t for t in range(P) if good(pow(2,t,m))}
    assert all(t in S for t in [0,2,8] if t<P)
    if k in [3,10,15,20]: print(k,P,len(S),sorted(S)[:8])
    if k==20: break
    u=pow(2,P,3*m)
    new=[]
    for t in S:
        v=pow(2,t,3*m)
        w=[v,v*u%(3*m),v*u*u%(3*m)]
        assert sorted(x//m for x in w)==[0,1,2]
        new.extend(t+j*P for j,x in enumerate(w) if x<2*m)
    S=new
    m*=3
    P*=3

# Every 0 <= t < P surviving all digits occurs in S. Filter by longer suffixes.
for k in range(25,126,5):
    m=3**k
    S=[t for t in S if good(pow(2,t,m))]
    print('suffix digits, survivors, least exponents',k,len(S),sorted(S)[:6])
    if len(S)==3: break
assert sorted(S)==[0,2,8]
