# 062 · The equilateral triple on every rational grid

[Main investigation](062.md) · [Lean source](Thirds.lean) · [Catalog](../../catalog/GreensOpenProblems/062.md)

## Formal statement

For a positive integer p and any integer w, impose the condition that for every triple of integers a,b,c with sum divisible by p, some entry differs from a multiple of p by at most w. The Lean theorem `Thirds.grid_iff` says this holds **exactly when** $w\ge\lfloor p/3\rfloor$. This is a result over all moduli. Neither primality nor a search cutoff enters.

* `interior` identifies a miss with a residue strictly between w and p−w, including negative inputs.
* `residue_sum` and `no_middle` exclude sums of reduced residues strictly between p and 2p.
* `upper` observes that three misses would force such a sum at or above the threshold.
* `lower` exhibits $(d,d,-2d)$ for $d=\lfloor p/3\rfloor$ below the threshold.

## Written bridge to the geometry

Use unit normals $(1,0)$ and $(-1/2,\pm\sqrt{3}/2)$. Their sum is zero and any two are independent. Thus the normal coordinates of a freely varying point are precisely $(x,y,-x-y)$ for arbitrary real x,y. Distance to the nearest integer in these coordinates is the criterion for membership in the three rotated stripes.

For rational x,y take a common positive denominator p. Applying the grid theorem to the numerators at width $\lfloor p/3\rfloor$ puts at least one coordinate within $1/3$ of an integer. The union of the three corresponding subsets in the phase plane is closed because distance to the integers is continuous. It contains the dense rational phase pairs, hence every pair. The phases $(1/3,1/3,-2/3)$ attain the threshold. In particular these three rotations work at width $1/3$ and fail at every smaller width. This is about the fixed triple. Global minimality over other triples requires a separate argument.

## Counting the holes

For another check, choose the first two residues uniformly and set the third to their negative sum modulo p. For nonnegative w let $h=\max(0,p-3w-1)$. The number of ordered phase pairs missed is $h(h-1)$. Indeed a missed triple has residue sum p or 2p. At sum p, subtract w from each residue to get a composition of p−3w into three positive parts. The upper constraints hold automatically since each original residue is at most p−2w−2. There are $\binom h2$ such triples. Reflection bijects them with those of sum 2p. Hence at real width $0\le\varepsilon<1/3$ the fraction of missed grid pairs for $w=\lfloor p\varepsilon\rfloor$ tends to $(1-3\varepsilon)^2$.

## Verification scope

Run `lake env lean batches/012/Thirds.lean` from the project root using Lean 4.16.0. All six declarations compiled and their axiom lists contain only subsets of `propext`, `Quot.sound` and `Classical.choice`. The geometric transfer and counting calculation are written arguments. The Lean file does not use Mathlib, quantify over arbitrary rotations or prove the upstream minimum formula.

The following independent Python check passed at all 2,015 parameter pairs shown.

```python
for p in range(1,63):
    for w in range(p+1):
        holes=sum(1 for a in range(p) for b in range(p)
                  if all(w<x<p-w for x in (a,b,(-a-b)%p)))
        h=max(0,p-3*w-1)
        assert holes == h*(h-1)
        assert (holes == 0) == (w >= p//3)
```
