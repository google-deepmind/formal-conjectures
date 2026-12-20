from math import isqrt
N=2000000
s=bytearray([1])*(N+1)
s[:2]=bytes(2)
for p in range(2,isqrt(N)+1):
    if s[p]:
        s[p*p::p]=bytes((N-p*p)//p+1)
exceptions=[]
records=[]
for q in range(2,N+1):
    if s[q]:
        for b in range(1,isqrt((q-2)//2)+1):
            if s[q-2*b*b]:
                if not records or b>records[-1][1]:
                    records.append((q,b))
                break
        else:
            exceptions.append(q)
assert exceptions==[2,3,17,137,227,977,1187,1493]
print(617,sum(s),exceptions,records[-4:])
