"""ID 085. Exact minimum square bases and incident-edge tests."""
from collections import Counter
from itertools import combinations


def minimum(n):
    squares=[i*i for i in range(1,n+1)]
    options={x:[{a,x-a} for a in range(x//2+1)] for x in squares}
    nodes=0
    def search(A,cap):
        nonlocal nodes
        nodes+=1
        todo=[x for x in squares if not any(x-a in A for a in A)]
        if not todo:
            return A
        left=cap-len(A)
        if left==0 or len(todo)>left*len(A)+left*(left+1)//2:
            return None
        if left==1:
            possible=None
            for x in todo:
                end={x-a for a in A if a<=x}
                if x%2==0:
                    end.add(x//2)
                possible=end if possible is None else possible & end
                if not possible:
                    return None
            return A|{min(possible)}
        x=todo[0]
        for pair in sorted(options[x],key=lambda p:len(p-A)):
            ans=search(A|pair,cap)
            if ans is not None:
                return ans
        return None
    for m in range(2,n+2):
        ans=search({0,1},m)
        if ans is not None:
            assert len(ans)==m and set(squares)<={x+y for x in ans for y in ans}
            return sorted(ans),nodes


def audit(n,A):
    edges=[next((a,i*i-a) for a in A if a<=i*i-a and i*i-a in A)
           for i in range(1,n+1)]
    costs=Counter(j*j-i*i for i,j in combinations(range(1,n+1),2))
    t=0
    for k in range(len(A)+1):
        for U in combinations(A,k):
            adj={a:set() for a in A}
            touched=0
            for a,b in edges:
                if a in U:
                    adj[b].add(a)
                if b in U:
                    adj[a].add(b)
                touched+=int(a in U or b in U)
            D={b-a for a,b in combinations(U,2)}
            I=sum(map(len,adj.values()))
            W=sum(len(S)*(len(S)-1)//2 for S in adj.values())
            assert touched<=I and W<=sum(costs[d] for d in D)
            assert I*I<=len(A)*(I+2*W)
            t+=1
    return t


if __name__=="__main__":
    assert __debug__
    for n in range(1,17):
        A,nodes=minimum(n)
        print("085 n, minimum, nodes, subsets, basis",n,len(A),nodes,audit(n,A),A,flush=True)
