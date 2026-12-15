# Ternary powers of two: modular sieve

Status: rigorous elementary partial result; no full solution, no Lean compilation, no novelty claim.
Frozen source: https://github.com/google-deepmind/formal-conjectures/blob/91804c04e56b45f7b1a8c398737b9df77a3118d8/FormalConjectures/Arxiv/2107.12475/CollatzLike.lean#L51-L52
Target: Arxiv.2107.12475.CollatzLike, asserting that every 2^n for n>8 has a ternary digit 2.

## Proposition

For k>=1, the exponents n whose k least significant ternary digits of 2^n (padded with zeros) contain no 2 belong to exactly 2^(k-1) residue classes modulo 2*3^(k-1). Their natural density is (1/2)*(2/3)^(k-1). The set of exponents for which *all* ternary digits avoid 2 has natural density zero.

## Proof

The order of 2 modulo 3^k is 2*3^(k-1). Indeed, modulo 3 it is 2; v_3(4^(3^j)-1)=j+1 by induction using x^3-1=(x-1)(x²+x+1), with v_3(x²+x+1)=1 whenever x=1 mod 3. More generally raising x=1 mod 3 to an exponent coprime to 3 preserves v_3(x-1), by the geometric sum modulo 3. These identities establish the stated order. Since the group of units has that cardinality, exponentiation by 2 bijects the residue classes of exponents with units modulo 3^k.

A unit with no digit 2 has least significant digit 1; each of its other k-1 digits independently belongs to {0,1}. There are exactly 2^(k-1) such residues. The exponent sets are periodic with the claimed density. Every global counterexample belongs to each of these periodic sets, so its upper natural density is bounded by (1/2)*(2/3)^(k-1) for every k. Taking k to infinity proves density zero. This does not prove that the exceptional set is finite or consists only of 0, 2, 8.

## Exact reproducible check

```python
for k in range(1,11):
    m=3**k
    period=2*3**(k-1)
    x=1
    good=[]
    for r in range(period):
        y=x
        while y and y%3!=2:
            y//=3
        if y==0:
            good.append(r)
        x=2*x%m
    assert x==1 and len(good)==2**(k-1)
    print(k,period,len(good))
```

Executed for k=1,...,10; the largest period was 39366, with 512 admissible classes. For k=3 the surviving classes are 0,2,6,8 modulo 18.

Remaining obligation: exclude all exponents n>8 surviving every finite digit condition. Density zero does not establish this. No upstream change to the research-open theorem is warranted from this result alone.
