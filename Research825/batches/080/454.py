"""Quadratic character decomposition on inertia orbits for elementary 2-groups."""
def sign(a,x):
    return (-1)**((a&x).bit_count())
def subspaces(n):
    spaces={frozenset([0])}
    for _ in range(n):
        spaces|={H|{h^b for h in H} for H in spaces for b in range(2**n) if b not in H}
    return spaces
def test(n):
    G=range(2**n)
    count=0
    spaces=subspaces(n)
    assert len(spaces)==[1,2,5,16,67][n]
    for I in spaces:
        # One representative from each possible sign character of inertia.
        reps={tuple(sign(a,i) for i in sorted(I)):a for a in G}
        for a in reps.values():
            chars=[c for c in G if all(sign(c^a,i)==1 for i in I)]
            assert len(chars)*len(I)==len(G)
            for g in G:
                plus=sum(sign(c,g)==1 for c in chars)
                minus=len(chars)-plus
                # On I-cosets translation either fixes each coset with a sign
                # or pairs them into two-cycles of sign product +1.
                if g in I:
                    assert plus-minus==sign(a,g)*len(chars)
                else:
                    assert plus==minus
                # Compare det(1-XF) coefficient by coefficient.
                P=[1]
                for c in chars:
                    A=P+[0]
                    for j,v in enumerate(P):
                        A[j+1]-=sign(c,g)*v
                    P=A
                from math import comb
                d=1 if g in I else 2
                u=sign(a,g) if d==1 else 1
                m=len(chars)//d
                assert all(v==(comb(m,i//d)*(-u)**(i//d) if i%d==0 else 0)
                           for i,v in enumerate(P))
                count+=1
    print("454 rank, inertia subspaces, polynomial checks",n,len(spaces),count)
for n in range(5):
    test(n)
# In a quotient even entire factors with nonnegative orders may leave a pole.
orders=[(a,b) for a in range(10) for b in range(10)]
assert sum(a-b<0 for a,b in orders)==45
