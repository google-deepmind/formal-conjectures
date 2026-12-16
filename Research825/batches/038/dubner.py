"""ID 237. Integer center convolution and a seven-residue mass inequality."""
from itertools import product
from math import isqrt

N = 100000
bound = 6*N+1
prime = bytearray([1])*(bound+1)
prime[:2] = bytes(2)
for p in range(2,isqrt(bound)+1):
    if prime[p]:
        prime[p*p::p] = bytes((bound-p*p)//p+1)
centers = [j for j in range(1,N+1) if prime[6*j-1] and prime[6*j+1]]
assert all(j%5 in (0,2,3) and j%7 in (0,2,3,4,5) for j in centers if j!=1)
# The coefficient at every digit is bounded by the number of centers.
assert len(centers) < 65536
digits = bytearray(2*N+2)
for j in centers:
    digits[2*j] = 1
square = (int.from_bytes(digits,'little')**2).to_bytes(4*N+4,'little')
def count(k):
    return int.from_bytes(square[2*k:2*k+2],'little')
missing = [6*k for k in range(2,N+1) if not count(k)]
assert missing == [96,402,516,786,906,1116,1146,1266,1356,3246,4206]
# Independent direct test of the original twin-member definition at the threshold.
def twin(p):
    return p>=3 and prime[p] and (prime[p-2] or prime[p+2])
assert not any(twin(p) and twin(4208-p) for p in range(3,2105))
for k in range(702,1001):
    assert 2*count(k)==sum(twin(p) and twin(6*k-p) for p in range(3,6*k-2))
print('237 centers, last missing center sum, last even covered',len(centers),missing[-1],6*N+2)
print('237 minimum ordered count and first index above threshold',min((count(k),k) for k in range(702,N+1)))

checked = 0
for a,b,c,d,e in product(range(7),repeat=5):
    u = [a,0,b,c,d,e,0]
    conv = [sum(u[i]*u[(j-i)%7] for i in range(7)) for j in range(7)]
    assert 14*sum(u)**2 >= 15*7*min(conv)
    checked += 1
print('237 supported integer vectors',checked)
