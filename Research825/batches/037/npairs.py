"""ID 235. Exact finite check of the nested majority and padding."""
from itertools import product

def vote(row):
    t = len(row)//2
    return int(row.count(1)>t) - int(row.count(-1)>t)

tested = good = 0
for cells in product((-1,0,1), repeat=9):
    rows = [cells[i:i+3] for i in range(0,9,3)]
    result = vote([vote(row) for row in rows])
    for label in (-1,1):
        tested += 1
        if sum(row.count(label) >= 2 for row in rows) >= 2:
            good += 1
            assert result == label
assert vote([1,-1]) == 0
assert vote([vote([x,x,x]) for x in (-1,1)]) == 0
# A mere half of good rows is compatible with either correct label.
assert vote([vote(row) for row in ((1,1,-1),(1,1,-1),(-1,-1,-1))])==1
assert vote([1]*4+[-1]*5)==-1
print("235 signed matrices, strict successes", tested, good)
copies = 0
for m in range(15,21):
    seen = set()
    for r in range(5):
        for x in range(2**r):
            for j in range(2*m+1):
                prefix = "1"*r + "0" + (format(x,"0%db"%r) if r else "")
                w = prefix + format(j, "0%db"%(m-len(prefix)))
                assert len(w)==m and w not in seen
                seen.add(w)
    copies += len(seen)
print("235 collision-free padded inputs for k=1",copies)
