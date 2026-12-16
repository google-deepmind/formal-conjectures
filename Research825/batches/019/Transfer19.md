# 098 · Transfer from the no-four-collinear case

[Main report](098.md) · [Lean source](Transfer19.lean) · [Indexed statement](../../catalog/GreensOpenProblems/098.md)

**Conditional result.** The standalone proof reduces the ten-point conclusion to a linear cubic bound for sets with at most three points per line. It proves the combinatorial case split, including the choice of two avoiding lines. The projective, polynomial and analytic inputs remain separate.

## Model and hypotheses

For a finite set A of n distinct points, let R be the list of all distinct triple lines, each stored as a list of its distinct incident points in A. The row list has length m. The proposition `cubic s` means that s points of A lie on one cubic of total degree at most three. Restrict the quantified `family` to data arising from real affine configurations. Here are the required identifications.

* The R rows all have length at least three. Every point belongs to at most n/2 rows. Indeed, each such row uses at least two other points, and two distinct lines through the same point cannot share any other point. Points outside A occur in no row.
* The sum of $r(r-1)$ over the lengths r counts exactly the ordered distinct pairs with a third point. Each ordered pair determines one line.
* The restriction hypothesis selects ten points when a cubic contains at least ten. The product hypothesis uses the first four points from a row of length at least four, then three points each from two rows avoiding those already selected. These ten points are distinct and the product of the three line equations vanishes on all ten. The product polynomial is nonzero since the real polynomial ring is an integral domain.

These geometric facts explain the hypotheses. Their formal transport from the upstream types remains unchecked.

## Integer normalization and audited deductions

Fix a positive density c and choose a positive integer $D\ge 1/c$. Then $m\ge cn^2$ implies $n^2\le Dm$. The hypothesis `GreenThree` asks for a positive integer L depending on D so that, when all row lengths are at most three and $6n^2\le D\cdot\mathrm{ordered}(R)$, some cubic contains s points with $n\le Ls$. The linear bound at density $6/D$ supplies this after rounding the reciprocal of its output constant up. If the bound holds only beyond some threshold, increase L to cover that finite range by a singleton, using zero points in the empty case.

The theorem `transfer` uses the threshold $\max(\lfloor 7D/2\rfloor,9L)$. Above it, `threshold` gives $7n<2m$. In the four-point branch, `union` and `avoid` bound the rows meeting a forbidden list of length b by $bn/2$. The theorem `packing` applies this twice at b = 4 and 7. Otherwise `six` gives $6m\le\mathrm{ordered}(R)$, so `GreenThree` gives $Ls\ge n>9L$, forcing $s\ge10$.

All six named declarations compiled with Lean 4.16.0 and axiom dependencies contained in `propext`, `Quot.sound` and `Classical.choice`. Run `lake env lean batches/019/Transfer19.lean` from the repository root. The module does not certify the external linear bound or the complete indexed result.
