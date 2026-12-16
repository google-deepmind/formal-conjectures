"""ID 231. Check constants in a phase-volume estimate on rational samples."""
from fractions import Fraction as Q
from itertools import product
count=0
for i in range(-512,513):
    s=Q(i,512)
    F=s if abs(s)<=Q(1,2) else (1 if s>0 else -1)-s
    W=(1-s*s)**2/4
    assert abs(F)<=Q(1,2)
    if abs(s)>=Q(1,2):
        assert (s-s**3)*F >= Q(4,3)*W
    else:
        assert 0<=(s-s**3)*F and W<=Q(1,4)
    for z,b in product(range(-3,4),repeat=2):
        assert 2*abs(z*b*F)<=Q(z*z,2)+Q(b*b,2)
        count+=1
# Two possible transverse ends may alternate as the cheaper choice.
for j in range(1,51):
    r=2**j
    volumes=[r**3,r**4][::(-1)**j]
    assert min(volumes)==r**3
print('231 rational Young tests and alternating scales',count,50)
