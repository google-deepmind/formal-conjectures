from math import isqrt
def prime(k):return k>1 and all(k%i for i in range(2,isqrt(k)+1))
p=[3,5,7,13,17,241]
assert prime(271129) and all(prime(q) and pow(2,24,q)==1 for q in p)
z=[{q for q in p if (271129*2**i+1)%q==0} for i in range(24)]
assert all(z) and all({q} in z for q in p)
s=[int(k) for k in open('survivors.txt') if prime(int(k))]
print(597,len(s),s[:10],{q:z.index({q}) for q in p})
