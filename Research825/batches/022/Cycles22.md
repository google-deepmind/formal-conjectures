# 116 · Comparing adjacent targets after conditioning on fixed points

[Report](116.md) · [Lean code](Cycles22.lean) · [Indexed statement](../../catalog/GreensOpenProblems/116.md)

**Verified finite reduction.** For a list L of positive lengths write $S(L)$ for its set of sublist sums, including zero. Define
$$
D_k=k-\max\{s\in S(L):s\le k\}.
$$
If $k+1$ belongs to $S(L)$, then $D_{k+1}=0$. Otherwise $D_{k+1}=D_k+1$. This gives the recursion in `gap`. When prepending m copies of 1, the target k becomes attainable exactly when $D_k\le m$.

## What Lean checks

* `spec` proves that `hits` is equivalent to existence of a sublist of the given sum. Equal lengths at different positions represent separate cycles. The recursion tries including or excluding the current occurrence. Its specification does not assume efficient execution.
* `zero`, `gap_le`, `gap_spec` and `threshold` verify the base case, gap bounds and precise test after adding the units.
* `loss` and `gain` separate the two ways the answer changes as the target moves from k to $k+1$. For a loss we need $k+1\notin S(L)$ and $m=D_k$. For a gain we need $k+1\in S(L)$ and $m<D_k$.
* `tail` and `difference` prove the finite weighted identity. For any integer weights $w_m$, let $B_k(M)$ sum them over $0\le m<M$ for which k is attainable after adding m units. For $M>k$,
$$
 B_k(M)-B_{k+1}(M)=
 \begin{cases}
 -\sum_{0\le m<D_k}w_m & k+1\in S(L),\\
 w_{D_k} & k+1\notin S(L).
 \end{cases}
$$

The result also permits zero lengths formally, which do not arise from permutation cycles. Reproduce from the repository root with `lake env lean batches/022/Cycles22.lean`. All nine named declarations compiled with Lean 4.16.0 and the axiom lists were contained in `propext`, `Classical.choice` and `Quot.sound`.

## Written bridge and remaining sign question

A permutation preserves a set precisely when the set contains the full orbit of each member, so its possible invariant cardinalities are sublist sums of the cycle lengths. Use the independent Poisson model described in [the source module](https://github.com/google-deepmind/formal-conjectures/blob/91804c04e56b45f7b1a8c398737b9df77a3118d8/FormalConjectures/GreensOpenProblems/87.lean). Draw $X_j$ independently with mean $1/j$ and Poisson law for $2\le j\le k+1$, and use $X_j$ copies of j in L. Larger lengths play no role. Multiplicities can also be capped at $\lfloor(k+1)/j\rfloor$ with their full upper tail assigned to the cap, since neither target needs more copies.

Take $M=k+1$ and integer $w_m=k!/m!$ for $m<M$. Both events hold when $m\ge M$, so the omitted terms cancel exactly. Divide by $e k!$ and average over L to get
$$
e\,(p(k)-p(k+1))=
\mathbb E\left[
\frac{\mathbf1_{k+1\notin S(L)}}{D_k!}
-
\mathbf1_{k+1\in S(L)}\sum_{m=0}^{D_k-1}\frac1{m!}
\right].
$$
The sum is empty at gap zero. For $k\ge1$, L empty gives a positive contribution, while a single part of size $k+1$ gives a negative one. A pointwise comparison therefore fails. The missing argument is strict positivity on average uniformly in k. The orbit correspondence, Poisson convergence, change of weights and final expectation are written steps outside the Lean verification.
