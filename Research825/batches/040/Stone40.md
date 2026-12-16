# 247 · A closed copy of the Stone space from a separated family

[Indexed question](../../catalog/Paper/247.md) · [Lean source](Stone40.lean) · [Research note](247.md)

**Necessary condition.** Suppose a compact Hausdorff space Y maps continuously onto the Stone space $\beta I$ of ultrafilters on a discrete set I. Then Y contains a closed copy of $\beta I$. In particular a positive answer to the indexed question would supply, for each I, a homogeneous compact Hausdorff space containing such a copy. The copy itself need not be homogeneous.

## Separating complementary subunions

Take the nonempty fibers $A_i$ over principal ultrafilters. For every $P\subseteq I$ the inverse image of the basic clopen $[P]=\{u:P\in u\}$ contains the union indexed by P. Its closed complement contains the complementary union. Thus the closures of those two unions are disjoint.

The Lean theorem `select` starts with **any** family satisfying just nonemptiness and this closure condition. It picks $r_i\in A_i$ and shows that the same disjointness holds for the selected points. Work on
$$
 K=\overline{\{r_i:i\in I\}}.
$$
Write $H(P)=\overline{\{r_i:i\in P\}}$. For each $x\in K$ let $u_x$ consist of all P with $x\in H(P)$. Closure of a finite union is the union of the closures, so exactly one of P and its complement belongs to $u_x$. If P and Q both belong then split P into its part in Q and its part outside Q. The latter closure misses x. This proves intersection closure. Upward closure follows by monotonicity. These are `decideSide`, `intersect` and `liftHit`. The theorem `principal` identifies the selected points.

## Surjectivity, injectivity and topology

For any ultrafilter u, every finite list of members of u has a common index by `finiteHit`. Its selected point witnesses the corresponding intersection. Compactness gives a point in every $H(P)$ with $P\in u$. This point belongs to K since I belongs to u. Testing complements shows its code equals u, as proved in `onto`.

For distinct $x,y\in K$, take disjoint neighborhoods of x and y. With O the first neighborhood, x is outside the closure of its complement and y is outside its closure. The indices whose selected points belong to O therefore distinguish the two codes by `separate`. Finally `clopen` exhibits the preimages of each basic clopen and its complement as traces of closed sets on K. On paper these facts make the code a continuous bijection from a compact space to a Hausdorff space, hence a homeomorphism.

## Limits of this reduction

The Lean structure `Space` takes closure laws, Hausdorff separation and a finite-intersection form of compactness as explicit hypotheses. This last form applies compactness to the closures of any family with nonempty finite intersections. The Lean file defines the ultrafilter laws internally and verifies nine declarations with only the standard axioms `propext`, `Classical.choice` and `Quot.sound`. Run `lake env lean batches/040/Stone40.lean` with Lean 4.16.0. Matching the definitions to Mathlib, topological continuity and the final homeomorphism argument remain on paper.

Two shortcuts fail. Using all the original pieces can collapse points in a single fiber. And K need not exhaust Y. For example the two endpoints of a closed interval satisfy the separation property for two singleton pieces, but connectedness precludes a continuous surjection from the interval onto a two-point discrete space. A next obligation is to obtain a global compatible family of clopen tests on a homogeneous compact domain. Nothing here proves that existence.
