"""ID 283. Ordered balanced blocks over a deleted matching in K(2,2,2,2)."""
from itertools import product,combinations,permutations
from collections import Counter

def build(U,V):
    adj=[set() for _ in range(16)]
    def edge(x,y):
        adj[x].add(y)
        adj[y].add(x)
    for x,y in combinations(range(8),2):
        if x//2!=y//2 and (x,y) not in {(0,2),(1,3),(4,6),(5,7)}:
            edge(x,y)
    for offset,block in ((8,U),(12,V)):
        for x,y in combinations(range(offset,offset+4),2):
            edge(x,y)
        for i,word in enumerate(block):
            for j,b in enumerate(word):
                edge(offset+i,2*j+b)
    return adj

def clique(adj,active):
    best=0
    while len(active)>best:
        x=active.pop()
        best=max(best,1+clique(adj,active & adj[x]))
    return best

def extend(adj,H):
    out=list(H)
    for off in (8,12):
        for colors in permutations(range(7),4):
            if all(colors[i]!=H[y] for i in range(4) for y in adj[off+i] if y<8):
                out.extend(colors)
                break
        else:
            return False
    assert all(out[i]!=out[j] for i in range(16) for j in adj[i])
    return True

def run():
    blocks=[b for b in combinations(product(range(2),repeat=4),4)
            if all(sum(col)==2 for col in zip(*b))]
    hist=Counter()
    for U,V in product(blocks,repeat=2):
        A=build(U,V)
        assert all(len(A[x])==9 for x in range(8))
        assert all(len(A[x])==7 for x in range(8,16))
        w=clique(A,set(range(16)))
        k=(9+w+2)//2
        hist[w,k]+=1
        if w==4:
            assert k==7
            assert not extend(A,[0,0,1,1,2,2,3,3])
            assert extend(A,[0,4,1,1,2,2,3,3])
    print("283 choices / histogram (omega,k)",len(blocks)**2,sorted(hist.items()))

if __name__=="__main__":
    run()
