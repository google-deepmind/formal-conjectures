"""Order 11. Exact cover over triple orbits under simultaneous 5-cycles."""
from collections import Counter
from itertools import product

def enumerate_squares(swap,d):
    pair = lambda t,i,j,a: 1 << (20*t+10*i+5*j+a%5)
    free = (1<<60)-1
    for i in range(2):
        free ^= pair(0,i,i^swap,(1-2*i)*d)
        free ^= pair(1,i,i,0) | pair(2,i,i,0)
    options = [[] for _ in range(60)]
    for i,j,k in product(range(2),repeat=3):
        for a,b in product(range(5),repeat=2):
            mask = pair(0,i,j,a) | pair(1,i,k,b) | pair(2,j,k,b-a)
            if mask & free == mask:
                for t in range(3):
                    options[(mask >> (20*t) & ((1<<20)-1)).bit_length()-1+20*t].append((mask,4*i+2*j+k))
    freq = Counter()
    cells = [0]*8
    def visit(U):
        if not U:
            freq[sum(cells[i]*cells[7-i] for i in range(4))] += 1
            return
        V=U
        best=None
        while V:
            bit=V&-V
            V-=bit
            opts=[(mask,t) for mask,t in options[bit.bit_length()-1] if U&mask==mask]
            if not opts: return
            if best is None or len(opts)<len(best): best=opts
            if len(best)==1: break
        for mask,t in best:
            cells[t]+=1
            visit(U^mask)
            cells[t]-=1
    visit(free)
    return freq

for cfg, expected in [((0,0),{12:3240,20:194040}),((0,1),{12:4590,20:224010}),((1,0),{5:810,17:57960,21:165566})]:
    result=enumerate_squares(*cfg)
    assert result==expected
    print(cfg, sorted(result.items()), flush=True)

def seven():
    from itertools import combinations, permutations
    profiles = []
    for D in combinations(range(1,7),3):
        ways = Counter()
        for X in permutations(range(1,7),3):
            Y = [(x+d)%7 for x,d in zip(X,D)]
            if 0 not in Y and len(set(Y))==3:
                ways[sum(1<<x for x in X), sum(1<<y for y in Y)] += 1
        profiles.append(ways)
    hist=Counter()
    for A,B in product(profiles,repeat=2):
        comb=Counter()
        for (r,c),n in A.items():
            for (s,t),k in B.items():
                if r^s==126:
                    comb[126^c,126^t]+=n*k
        for C in profiles:
            hist[sum(v*C[key] for key,v in comb.items())]+=1
    assert (min(hist),max(hist),sum(hist.values()),sum(v*k for k,v in hist.items()))==(1,18,8000,47544)
    print(min(hist),max(hist),hist[0],sum(hist.values()),sum(v*k for k,v in hist.items()))
seven()

def five():
    from itertools import permutations
    P=list(permutations(range(5)))
    stats=Counter()
    def fill(rows):
        if len(rows)==5:
            stats[sum(len({rows[r][perm[r]] for r in range(5)})==5 for perm in P)]+=1
            return
        for line in P:
            if line[0]==len(rows) and all(all(x!=y for x,y in zip(line,row)) for row in rows):
                fill(rows+[line])
    fill([P[0]])
    print('Reduced fixed squares', stats)
    assert sum(stats.values())==56 and min(stats)>0
five()
