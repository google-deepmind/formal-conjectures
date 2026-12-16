"""ID 169. Periodic screens for exotic spheres from cited external inputs."""
from math import gcd,lcm
from fractions import Fraction
from itertools import product
from collections import Counter

bmq={2,6,8,10,14,18,20,22,26,28,32,34,40,42,46,50,52,54,58,60,66,68,
     70,74,80,82,90,98,100,102,104,106,110,114,116,118,122,124,128,
     130,136,138,142,146,148,150,154,156,162,164,170,178,186}
adams={n for n in range(192) if n%8==2}
assert adams<=bmq
cd={48,72,120,144,168}
two=bmq|cd
stems={(i,j):16*i-4*j-2 for i,top in [(1,1),(2,1),(3,2),(5,1),(6,3),(9,8)]
       for j in range(1,top+1)}
three=set(stems.values())|{10*i+72*s for i in range(1,5) for s in (0,1)}
L=lcm(192,144)
both={n for n in range(0,L,2) if n%192 in two and n%144 in three}
# Second computation of overlaps by the generalized Chinese remainder theorem.
d=gcd(192,144)
joint={a+192*((b-a)//d*pow(192//d,-1,144//d)%(144//d))
       for a,b in product(two,three) if (b-a)%d==0}
assert joint==both
count=Counter((n%192 in two,n%144 in three) for n in range(0,L,2))
assert count[1,0]+count[1,1]==len(two)*(L//192)
assert count[0,1]+count[1,1]==len(three)*(L//144)
print("169 period, two, three, both",L,len(two),sorted(three),len(both))
print("169 coverage by prime, fraction of even classes",sorted(count.items()),
      1-Fraction(count[0,0],L//2))
def screened(n):
    assert n>4 and n not in {5,6,12,56,61}
    return n%2==1 or n<140 or n%192 in two or n%144 in three
print("169 first ten unresolved by this screen",[n for n in range(140,400) if not screened(n)][:10])
print("169 joint mod 576",sorted(both))
print("169 extra classes contributed by three",[n for n in range(0,L,2)
                                                 if n%144 in three and n%192 not in two])
