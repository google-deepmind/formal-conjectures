# 298–299 · A two-stage sequence obstruction

[Large compact spaces](../../catalog/Paper/298.md) · [Failure of first countability](../../catalog/Paper/299.md) · [Lean source](Bases49.lean)

**Partial characterization.** In any Hausdorff space with the [specified weak base](https://github.com/google-deepmind/formal-conjectures/blob/91804c04e56b45f7b1a8c398737b9df77a3118d8/FormalConjectures/Paper/WeaklyFirstCountable.lean#L30-L48), failure of first countability is equivalent to the existence of a point x, a single natural m, a sequence $y_i$ and an array $z_{ij}$ with

$$
 y_i\to x,\qquad z_{ij}\to y_i\quad(j\to\infty),\qquad
 z_{ij}\notin V(x,m)\quad\text{for all }i,j.
$$

There is no requirement that the rows be disjoint or the points distinct. This is a convergence pattern, with no assertion of an embedded topological copy of a particular space. Even allowing repeated indices and arbitrary ordering, no sequence chosen from the array converges to x. Compactness and cardinal estimates are separate obligations.

## Why the patches control sequences

The predicates on X satisfying the weak-base openness criterion form a topology. Arbitrary unions inherit a witnessing patch from one member, while finite intersections use the larger of two witness indices. By the source hypothesis this topology agrees with the given one.

Fix a convergent sequence s with limit x. Remove the values of all terms outside $V(x,m)$. The remaining set U contains that patch. For $y\in U$ distinct from x choose disjoint open sets around x and y. A tail of s lies in the first. Shrink the weak patch at y inside the second to exclude the finitely many earlier values distinct from y, using Hausdorff separation and nesting. Any term equal to y was retained. This proves U open. Convergence now puts a tail inside U, so a tail lies in the patch. This argument never assumes the patch itself open.

Write $S(A)$ for the set of limits of sequences in A, allowing constant sequences. The tail property gives $x\in S(A)$ only if every patch at x meets A. Conversely choose one point of A in each patch. Nesting yields convergence.

## Why two stages suffice

First countability implies the Fréchet–Urysohn property by choosing from successive basic neighborhoods. Conversely if this property holds, each patch contains x in its interior. Otherwise the complement has x in its closure, contradicting the tail property for a sequence in the complement converging to x. The interiors therefore form a decreasing countable local base.

If $S(S(A))\subseteq S(A)$, the complement of $S(A)$ is open. Indeed if each patch at y met $S(A)$, the patch characterization would place y in $S(S(A))$. Thus $S(A)$ contains the closure of A. Failure of first countability forces some A with $x\in S(S(A))\setminus S(A)$. Choose the witnessing sequences and a patch missing A to obtain the displayed obstruction.

Conversely every open neighborhood of x meets the array by two successive applications of convergence. Under first countability there would then be a sequence of array entries converging to x, contradicting the fixed missing patch. An array with exclusions only at varying indices $m_{ij}$ would not justify this step.

## Verification scope

Lean 4.16.0 with Std compiled eight declarations. Named axiom checks report only propext, Classical.choice and Quot.sound. The file spells out convergence, closure, Hausdorff separation and the decreasing countable open base using predicates. An ordinary countable local base can be made decreasing and open by taking interiors and finite initial intersections. The identification with the upstream Mathlib classes is written. No compact example or ZFC nonexistence proof follows. Any proposed compact Hausdorff construction for 299 must simultaneously preserve the weak-base openness criterion and the fixed missing patch.
