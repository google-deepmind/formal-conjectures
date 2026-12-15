"""Reconstruct the numerical data of lukasimons, teorth/equational_theories #1538.
This independent generator emits a table literal for a Lean kernel check.
"""
from pathlib import Path
import hashlib,sys
CYCLES = (
    (0, 27, 135, 33, 16, 22, 28, 56, 17, 88, 228, 11, 38),
    (39, 50, 230, 6, 49, 58, 78, 206, 211, 242, 252, 44),
    (5, 130, 263, 89),
)
PENTAGONS = (
    (0, 268, 77, 198, 213), (0, 240, 352, 64, 174),
    (0, 86, 275, 355, 12), (0, 181, 286, 357, 106),
    (0, 201, 297, 360, 167), (0, 65, 308, 368, 266),
    (0, 273, 319, 358, 259), (0, 87, 330, 376, 224),
    (0, 257, 341, 359, 157), (0, 179, 276, 250, 202),
    (0, 120, 280, 262, 145), (0, 61, 289, 42, 1),
    (0, 83, 293, 207, 272), (0, 156, 298, 182, 208),
    (0, 9, 300, 109, 216), (0, 19, 318, 116, 247),
    (0, 108, 314, 98, 146), (0, 48, 326, 197, 105),
    (0, 161, 325, 173, 35), (0, 92, 339, 122, 95),
    (0, 13, 336, 190, 172), (0, 4, 346, 175, 244),
    (0, 192, 350, 131, 183),
)

def encode(i,j,k): return i%11+11*(j%5)+55*(k%5)
def act(base,u):
    a,b,c = base%11,base//11%5,base//55
    if u<275: return encode(a+u%11,b+u//11%5,c+u//55)
    if u<352: return u-u%11 + (a+u)%11
    v=u-352
    return 352+(v%5+b)%5+5*((v//5+c)%5)

def build():
    tables = [dict() for _ in range(377)]
    def put(r,c,z):
        if not (c not in tables[r] and 0<=z<377): raise ValueError((r,c,z))
        tables[r][c]=z
    for g in range(275):
        for cyc in CYCLES:
            for i,z in enumerate(cyc):
                put(g,act(g,z),act(g,cyc[(i+1)%len(cyc)]))
        for t in range(1,5):
            put(g,act(g,encode(0,-t,t)),act(g,encode(0,t,-t)))
        for pent in PENTAGONS:
            q=[act(g,z) for z in pent]
            for i in range(5):
                for h in range(1,5):
                    put(q[i],q[(i+h)%5],q[(i-h)%5])
    for y in range(275,352):
        for x in range(275,352):
            put(y,x,275+11*((4*((y-275)//11)+(x-275)//11)%7)+(2*x-y)%11)
    for y in range(25):
        for x in range(25):
            put(352+y,352+x,352+(2*y-x)%5+5*((2*(y//5)-x//5)%5))
    data=[[row[x] for x in range(377)] for row in tables]
    for row in data:
        if sorted(row)!=list(range(377)): raise ValueError("Not a permutation")
    bad=[x for x in range(377) if data[data[data[x][x]][x]][x]!=x]
    if bad!=list(range(275)): raise ValueError(bad)
    if not all(data[y][data[x][data[data[y][x]][y]]]==x for x in range(377) for y in range(377)):
        raise ValueError("E677 failed")
    digest=hashlib.sha256(''.join(' '.join(map(str,row))+'\n' for row in data).encode()).hexdigest()
    if digest!='b19ebe34159e7744809ed4812fae52d0c69adffff3d00c03bfadd7839092e148':
        raise ValueError(digest)
    print("order 377; all 142129 ordered pairs satisfy E677; 275 failures of E255; SHA256",digest)
    return data

def expr(data,i,j,indent='  '):
    if i+1==j:
        return indent+hex(sum(x << (9*k) for k,x in enumerate(data[i])))
    k=(i+j)//2
    return indent+f'bif Nat.ble y {k-1} then\n'+expr(data,i,k,indent+'  ')+'\n'+indent+'else\n'+expr(data,k,j,indent+'  ')

if __name__=='__main__':
    data=build()
    Path("Table.lean").write_text("-- Numerical witness from https://github.com/teorth/equational_theories/issues/1538\nnamespace E677\n\ndef row (y : Nat) : Nat :=\n"+expr(data,0,377)+"\nend E677\n")
