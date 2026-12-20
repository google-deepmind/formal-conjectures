"""Balanced pair test. Bit j encodes membership of j."""
N=2000000
def T(i):return i*(i+1)*(i+2)//6
S=[]
while T(len(S))<=N:S.append(T(len(S)))
mask=(1<<(N+1))-1
def shift(A,L):
    out=0
    for v in L:out|=A<<v
    return out&mask
def pairs(parity):
    return {2*T(a)+(a+1)*b*b for a in range(len(S)) for b in range(min(a,len(S)-1-a)+1)
            if (a+b)%2==parity and 2*T(a)+(a+1)*b*b<=N}
E,O=pairs(0),pairs(1)
for A,ls in ((E,S[::2]),(O,S[1::2])):
    assert A=={a+b for a in ls for b in ls if a+b<=N}
def bits(L):
    a=0
    for v in L:a|=1<<v
    return a
# Same parity within each pair. The two pairs may have different parities.
Q=shift(shift(bits(E|O),S[::2]),S[::2])|shift(shift(bits(E|O),S[1::2]),S[1::2])
assert shift(Q,S)==mask
A=1
for _ in range(4):A=shift(A,S)
assert Q|A==A
print("543 pairs, missed by paired four, unrestricted four",len(E),len(O),N+1-Q.bit_count(),N+1-A.bit_count())
for Z in Q,A:
    B=0
    for i,t in enumerate(S):
        B|=(Z<<t)&mask
        if B==mask:break
        last=(mask^B).bit_length()-1
    assert B==mask
    print("543 least uniform maximum single index through",N,i,"last witness before closure",last)
