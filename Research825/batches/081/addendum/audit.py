"""Audit the coverage of the completed trees, without re-running those trees."""
from pathlib import Path
D = Path(__file__).parent
rows=[tuple(map(int,t.split())) for t in (D/'trees.txt').read_text().splitlines()]
primes={i for i in range(38,4000) if all(i%d for d in range(2,i))}
assert len(primes)==538
assert 5*7*37*4000**3 < 6*6*36*3999**3
assert len(rows)==len(set(i for i,*_ in rows))
assert all(i in primes and n>0 and t>=0 and m>=0 for i,n,t,m in rows)
print('completed',len(rows),'unresolved',sorted(primes-set(i for i,*_ in rows)))
print('nodes',sum(n for _,n,_,_ in rows),'tested',sum(t for _,_,t,_ in rows),
      'largest',max(m for *_,m in rows))
