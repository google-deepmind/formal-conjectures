"""Optional NumPy cross-check for the entire Gilbreath edge scan."""
import numpy as np
a=np.ones(2000001,dtype=bool)
a[:2]=False
for i in range(2,1415):
    if a[i]:
        a[2*i::i]=False
p=np.nonzero(a)[0]
v=p.copy()
h=np.zeros(len(v),dtype=np.int32)
for k in range(1,625):
    v=np.abs(np.diff(v))
    assert v[0]==1
    if k>=113:
        assert (v[1:]<=2).all() and (v[1:]%2==0).all()
        h[k+1:]+=v[1:]//2
result=(len(p),int(h[999:].min()),999+int(h[999:].argmin()),int(np.diff(p).max()))
assert result==(148933,203,87943,132)
print(result)
