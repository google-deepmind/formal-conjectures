"""Reproduce the two lower bounds and check bounded changes near each witness."""
from pathlib import Path
import json
import re

def aps(n,k):
    for d in range(1,(n-1)//(k-1)+1):
        for a in range(1,n-(k-1)*d+1):
            yield range(a,a+k*d,d)

def check_witness(red,n,k):
    assert set(red) <= set(range(1,n+1)) and len(red)==len(set(red))
    red=set(red)
    counts=[]
    for length,colour in ((3,red),(k,set(range(1,n+1))-red)):
        count=0
        for seq in aps(n,length):
            count+=1
            assert not colour.issuperset(seq), seq
        # Independently enumerate all endpoint pairs, with divisibility filter.
        endpoint_count=0
        for a in range(1,n):
            for b in range(a+1,n+1):
                d,r=divmod(b-a,length-1)
                if r: continue
                endpoint_count+=1
                assert any(a+i*d not in colour for i in range(length))
        assert count==endpoint_count
        counts.append(count)
    return counts

def mask(points):
    return sum(1 << (i-1) for i in points)

def conflicts(n,k):
    # Store a constraint as (mask of progression, forbidden red pattern).
    by_point=[[] for _ in range(n)]
    constraints=[]
    for length in (3,k):
        for seq in aps(n,length):
            m=mask(seq)
            pair=(m,m if length==3 else 0)
            constraints.append(pair)
            for i in seq: by_point[i-1].append(pair)
    return by_point,constraints

def exclude(red,n,tables,radius,slot):
    by_point,constraints=tables
    # Position slot is fixed and is excluded from the Hamming budget.
    nodes=0
    def visit(word,allowed,budget,bad):
        nonlocal nodes
        nodes+=1
        assert bad, ('valid extension found', word)
        if not budget: return
        best=n+1
        used=pack=0
        for m,t in bad:
            avail=m&allowed
            if not avail: return
            if not used & avail:
                pack+=1
                if pack>budget: return
                used|=avail
            if avail.bit_count()<best:
                best=avail.bit_count()
                branch=avail
        # Disjoint branches according to first changed bit in this conflict.
        while branch:
            bit=branch & -branch
            branch ^= bit
            allowed ^= bit
            nxt=word^bit
            remain=[(m,t) for m,t in bad if not m&bit]
            for m,t in by_point[bit.bit_length()-1]:
                if nxt&m==t: remain.append((m,t))
            visit(nxt,allowed,budget-1,remain)
    initial=[(m,t) for m,t in constraints if red&m==t]
    visit(red,((1<<n)-1) ^ (1<<(slot-1)),radius,initial)
    return len(initial),nodes

def main():
    for k,n in [(21,415),(22,463)]:
        red=json.loads(Path(__file__).with_name('red.json').read_text())[str(k)]
        lean = Path(__file__).with_name('MixedMasks.lean').read_text()
        literal = re.search(rf'def red{k} : Nat :=\s*(0x[0-9a-f]+)', lean).group(1)
        assert int(literal,16) == mask(red)
        print(k,n,len(red),check_witness(red,n,k),flush=True)
        tables=conflicts(n+1,k)
        nodes=roots=0
        for slot in (1,n+1,*range(2,n+1)):
            shifted=mask(i+(i>=slot) for i in red)
            for col in ['red','blue']:
                word=shifted|((col=='red')<<(slot-1))
                # Every extension has prefix and suffix distance at least
                # eleven by the endpoint searches. Triangle inequality can
                # therefore prune some of the interior searches.
                radius=10 if slot in [1,n+1] else 7
                if radius==7:
                    dist=min(((word>>1)^mask(red)).bit_count(),
                             ((word&((1<<n)-1))^mask(red)).bit_count())
                    if dist+radius<=10: continue
                num,calls=exclude(word,n+1,tables,radius,slot)
                nodes+=calls
                roots+=1
                if slot in [1,n+1]: print(k,slot,col,num,calls,flush=True)

        print(k,roots,nodes,flush=True)
if __name__=='__main__':
    assert __debug__
    main()
