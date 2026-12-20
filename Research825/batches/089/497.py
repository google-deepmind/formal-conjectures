def factors(n):
    A=[[] for i in range(n)]
    def f(i):
        if i==n:
            yield A
            return
        if len(A[i])==2:
            yield from f(i+1)
            return
        for j in range(max(A[i][-1]+1 if A[i] else 0,i+2),n-(i==0)):
            if len(A[j])<2:
                A[i].append(j);A[j].append(i)
                yield from f(i)
                A[i].pop();A[j].pop()
    yield from f(0)
def test(A):
    n=len(A)
    for k in range(4,n+1,2):
        for i in range(n):
            S={(i+j)%n for j in range(k)}
            while S:
                seen={S.pop()};q=list(seen)
                while q:
                    for w in A[q.pop()]:
                        if w in S: S.remove(w);q.append(w);seen.add(w)
                if len(seen)%2:break
            else:return (i,k)
def swap(A):return any((j+1)%len(A) in A[(i+1)%len(A)] for i,B in enumerate(A) for j in B)

def cycle(A):
    n=len(A)
    def walk(P):
        j=P[-1]
        if len(P)==n:
            if j in [1,n-1]+A[0] and P[1] not in [1,n-1]:return P
            return
        for w in A[j]+[(j+1)%n,(j-1)%n]:
            if w not in P:
                hit=walk(P+[w])
                if hit:return hit
    return walk([0])

def audit(A):
    n=len(A)
    assert all(len(set(a))==len(a)==2 and i in A[x] and (x-i)%n not in {0,1,n-1}
               for i,a in enumerate(A) for x in a)
    P=cycle(A)
    assert sorted(P)==list(range(n)) and P[1] in A[P[0]]
    assert all(j in A[i] or (j-i)%n in [1,n-1] for i,j in zip(P,P[1:]+P[:1]))
    return P

for n in range(5,11):
    counts=[0]*4
    for A in factors(n):
        k=2*bool(test(A))+bool(swap(A))
        counts[k]+=1
        audit(A)
    assert counts[:2]==[0,0]
    print('497',n,counts)

A=[[] for _ in range(16)]
for L in ([2,5,8],[3,15,1],[7,13,11],[6,0,10,4,12,9,14]):
    for x,y in zip(L,L[1:]+L[:1]):
        A[x].append(y)
        A[y].append(x)
assert not test(A) and not swap(A)
print('497 missed',audit(A))
