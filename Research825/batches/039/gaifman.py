"""ID 242. Check restriction and splitting for all binary labels on directed cycles."""
from itertools import product, permutations

def lifts(word):
    # The successor relation forces every automorphism of the cycle to be a rotation.
    n = len(word)
    ans = [set(), set()]
    for k in range(n):
        change = word[k] ^ word[0]
        if all(word[(i+k)%n] == (word[i]^change) for i in range(n)):
            ans[change].add(k)
    return ans

def check():
    total = onto = nonsplit = 0
    for n in range(2, 13):
        for word in product((0, 1), repeat=n):
            total += 1
            kernel, swaps = lifts(word)
            assert 0 in kernel
            if swaps:
                onto += 1
                assert len(kernel) == len(swaps)
                # A section of C2 exists iff some lift of its generator has square 1.
                if all((k+k)%n != 0 for k in swaps):
                    nonsplit += 1
                    assert n%4 == 0
    # Independent exhaustive enumeration on six vertices, P = {4,5}.
    successor = {(i, (i+1)%4) for i in range(4)}
    link = {(i,4+i%2) for i in range(4)}
    autos = [p for p in permutations(range(6)) if set(p[4:]) == {4,5}
             and all({(p[i],p[j]) for i,j in rel} == rel for rel in (successor,link))]
    assert len(autos) == 4
    assert {p[4:] for p in autos} == {(4,5),(5,4)}
    assert all(p[p[0]] == 2 for p in autos if p[4]==5)
    assert lifts((0,1,0,1)) == [{0,2},{1,3}]
    print("242 words / onto / onto nonsplit", total, onto, nonsplit)
    print("242 six-vertex automorphisms", autos)

if __name__ == "__main__":
    check()
