"""359. Backward first-passage cylinders and all-depth tail bound."""
from fractions import Fraction as F
def prefix(J):
    M=3**J
    covered=bytearray(M)
    inv=[pow(2,-j,M) for j in range(2*J+1)]
    counts=[]
    def visit(d,k,c):
        if 3**k>2**d:
            a=c*inv[d]%(3**k)
            covered[a::3**k]=bytes([1])*(M//3**k)
            return
        if 3**J<=2**(d+1):return
        visit(d+1,k,2*c)
        visit(d+1,k+1,2*c+3**k)
    visit(0,0,0)
    return sum(covered)
J=12
covered=prefix(J)
K=3**J
dct={0:1}
s=F(0)
for d in range(1,301):
    nxt={}
    for k,b in dct.items():
        nxt[k]=nxt.get(k,0)+b
        if 3**(k+1)>2**d:
            if k+1>J:s+=F(b,3**(k+1))
        else:
            nxt[k+1]=nxt.get(k+1,0)+b
    dct=nxt
tail=F(sum(b*3**k for k,b in dct.items()),4**d)
lo=F(covered,K)
hi=lo+s+tail
print('359 exact union',covered,K,'bounds in millionths',int(lo*10**6),1+int(hi*10**6))
print('359 tail past 300 in billionths upper',int(tail*10**9)+1)
print([prefix(i) for i in range(1,9)])
assert F(466446,10**6)<lo<=hi<F(477458,10**6)
assert tail<F(40,10**9)
# Compare first backward descent at fixed depth against residue sieve.
# At n>=d*2^d, at most d first steps suffice for the integer gap test.
def real(n,D):
    frontier={n}
    for _ in range(D):
        frontier={u for m in frontier for u in
                  ([2*m,(2*m-1)//3] if m%3==2 else [2*m])}
        if min(frontier)<n:return True
    return False

def slope(n,D):
    for k in range(1,D+1):
        for j in range(1,2**k,2):
            # j low bit means the last inverse step is odd.
            a=0
            c=0
            for b in range(k-1,-1,-1):
                c*=2
                if j>>b&1:
                    c+=3**a
                    a+=1
            if (1<<k)<3**a and ((n<<k)-c)%3**a==0: return True
    return False

for D in range(1,9):
    base=D*2**D
    for n in range(base,base+257):
        assert real(n,D)==slope(n,D)
print('359 fixed-depth cross-checks',8*257)
