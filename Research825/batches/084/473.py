"""ID 473. C++17 and GMP development headers required for the exact descent check."""
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
from fractions import Fraction as F
from math import factorial

N, W = 5000000, 1054
D = 15*N
assert sum(F(1,factorial(i)) for i in range(5))+F(1,100)<F(11,4)
assert 11**15<N*4**15
assert F(1)+F(1000,15)<68
a=b=1
odd=0
for k in range(1,50509):
    b*=2
    while a<b:
        a*=3
        odd+=1
    assert a>b and a<3*b
    if k<W:
        # Distances of either bracketing power, after worst rounding loss.
        assert (a-b)*1000*D > a*(D+1000*k)
        assert (3*b-a)*1000 > 3*b
    if k==50508:
        print("473 first inconclusive length",k,"odd",odd)
        assert (a-b)*D*W <= a*k*68
    else:
        assert (a-b)*D*W > a*k*68
with TemporaryDirectory() as tmp:
    exe=Path(tmp)/'descent'
    run(['g++','-std=c++17','-O3',str(Path(__file__).with_suffix('.cpp')),
         '-lgmpxx','-lgmp','-o',str(exe)],check=True)
    run([str(exe)],check=True)
