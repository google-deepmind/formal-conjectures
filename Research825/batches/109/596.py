"""Generate and independently check the bounded positive witnesses."""
import subprocess,tempfile
from pathlib import Path
from sympy import isprime
from hashlib import sha256
with tempfile.TemporaryDirectory() as d:
    exe=str(Path(d)/'enumerate')
    subprocess.run(['g++','-O3','-fopenmp','witness.cpp','-lgmpxx','-lgmp','-o',exe],check=True)
    data=subprocess.check_output([exe])
print('all witnesses SHA256',sha256(data).hexdigest())
rows=[tuple(map(int,l.split())) for l in data.splitlines()]
assert [k for k,n,a in rows]==list(range(1,271129,2))
for k,n,a in rows:
    if n<0:continue
    z=(k<<n)+1
    if n<19:
        assert z<2**37 and isprime(z)
    else:
        assert k<2**n and pow(a,(z-1)//2,z)==z-1
assert (1,0,0) in rows
small=[k for k,n,a in rows if n<0 and k<78557]
print(596,len(small),small[:10])
Path('survivors.txt').write_text(''.join(f'{k}\n' for k,n,a in rows if n<0))
