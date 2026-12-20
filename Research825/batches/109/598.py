from math import gcd
S=list(map(int,open('survivors.txt')))
assert 78557 in S
assert 17*4621==78557
# To refute a cover of period m it suffices to find ONE uncovered class.
def gap(k,m):
    z=(1<<m)-1
    for j in range(m):
        if gcd((k<<j)+1,z)==1:return j
    return None
for k in S+[271129]:
    if k in [78557,271129]:continue
    assert all(gap(k,m)!=None for m in range(1,1025))
for k,m0 in [(78557,36),(271129,24)]:
    good=[m for m in range(1,1025) if gap(k,m)==None]
    print(598,k,good[:8],len(good))
    assert good[0]==m0
print(598,len(S)-1,'other survivors without period through 1024')
# Recompute the witnesses and independently verify the supplied residues.
from math import lcm
import subprocess,tempfile
from pathlib import Path
with tempfile.TemporaryDirectory() as d:
    exe=str(Path(d)/'gap')
    subprocess.run(['g++','-O3','-fopenmp','gap.cpp','-lgmpxx','-lgmp','-o',exe],check=True)
    data=subprocess.check_output([exe],input=Path('survivors.txt').read_bytes())
    assert data==Path('gaps.txt').read_bytes()
M=lcm(*range(1,65537))
for t in range(1,513): M*=lcm(*range(1,t+1))
assert M.bit_length()==283158
gaps=[tuple(map(int,r.split())) for r in data.splitlines()]
assert [k for k,i in gaps]==[k for k in S if k!=78557]
for k,i in gaps:
    assert i>=0
    z=(k<<i)+1
    assert gcd(z,pow(2,M,z)-1)==1
print(598,len(gaps),M.bit_length(),max(i for k,i in gaps))
