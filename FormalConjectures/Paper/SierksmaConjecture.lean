/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import FormalConjecturesUtil

/-!
# Sierksma's conjecture on the number of Tverberg partitions (1979)

Tverberg's theorem (1966) states that any $(r - 1)(d + 1) + 1$ points in $\mathbb{R}^d$ can be
partitioned into $r$ nonempty subsets whose convex hulls have a common point; such a partition is
called a *Tverberg $r$-partition*. In 1979, Gerard Sierksma conjectured (offering a Dutch cheese
as a prize) that every configuration of $(r - 1)(d + 1) + 1$ labeled points in $\mathbb{R}^d$
admits at least $((r - 1)!)^d$ unordered Tverberg $r$-partitions.

The lower bound $((r - 1)!)^d$ is sharp: it is achieved by placing $d + 1$ tight clusters of
$r - 1$ points near the vertices of a $d$-simplex together with one point at the barycenter.
The case $d = 1$ is elementary, the case $r = 2$ is Radon's theorem, and the case $d = 2, r = 3$
was proved by Hell [He08]. While asymptotically sharp lower bounds have been established
[LS26] (see also [BS18] for earlier bounds and context), the exact bound $((r - 1)!)^d$ remains
open in general.

*References:*
* [Tv66] Tverberg, H. (1966). "A generalization of Radon's theorem." *J. London Math. Soc.* 41,
  pp. 123–128.
* [Si79] Sierksma, G. (1979). "Convexity without linearity; the Dutch cheese problem."
  University of Groningen.
* [VZ93] Vućić, A. and Živaljević, R. T. (1993). "Note on a conjecture of Sierksma."
  *Discrete Comput. Geom.* 9, pp. 339–349.
* [He08] Hell, S. (2008). "Tverberg's theorem with constraints." *J. Combin. Theory Ser. A* 115,
  pp. 1402–1416.
* [BS18] Bárány, I. and Soberón, P. (2018). "Tverberg's theorem is 50 years old: a survey."
  *Bull. Amer. Math. Soc.* 55, pp. 459–492. [arXiv:1712.06119](https://arxiv.org/abs/1712.06119)
* [LS26] Lopez, C. and Soberón, P. (2026). [arXiv:2612.22686](https://arxiv.org/abs/2612.22686)
* [MathWorld] Weisstein, E. W. "Sierksma's Conjecture."
  [MathWorld](https://mathworld.wolfram.com/SierksmasConjecture.html)
-/

@[expose] public section

namespace SierksmaConjecture

/-- A collection `P` of subsets of `Fin N` is an unordered *Tverberg `r`-partition* of a labeled
point configuration `x : Fin N → Fin d → ℝ` if `P` partitions `Fin N` into `r` nonempty pairwise
disjoint parts whose convex hulls share a common point. -/
def IsTverbergPartition {d N : ℕ} (x : Fin N → Fin d → ℝ) (r : ℕ)
    (P : Finset (Finset (Fin N))) : Prop :=
  P.card = r ∧
  (∀ A ∈ P, A.Nonempty) ∧
  (P : Set (Finset (Fin N))).PairwiseDisjoint id ∧
  P.biUnion id = Finset.univ ∧
  ∃ p : Fin d → ℝ, ∀ A ∈ P, p ∈ convexHull ℝ (x '' (A : Set (Fin N)))

/-- The number of unordered Tverberg `r`-partitions of a labeled point configuration `x`. -/
noncomputable def tverbergPartitionCount {d N : ℕ} (x : Fin N → Fin d → ℝ) (r : ℕ) : ℕ :=
  letI := Classical.decPred (IsTverbergPartition x r)
  (Finset.univ.filter (IsTverbergPartition x r)).card

/--
**Sierksma's conjecture (1979).**
For all integers $d \ge 1$ and $r \ge 2$, every configuration of $(r - 1)(d + 1) + 1$ labeled
points in $\mathbb{R}^d$ admits at least $((r - 1)!)^d$ unordered Tverberg $r$-partitions.
-/
@[category research open, AMS 5 52]
theorem sierksma_conjecture (d r : ℕ) (hd : 1 ≤ d) (hr : 2 ≤ r)
    (x : Fin ((r - 1) * (d + 1) + 1) → Fin d → ℝ) :
    ((r - 1).factorial) ^ d ≤ tverbergPartitionCount x r := by
  sorry

/-- For a constant configuration, every partition into `r` nonempty parts is a Tverberg
`r`-partition. -/
@[category API, AMS 5 52]
theorem isTverbergPartition_const {d N r : ℕ} (p : Fin d → ℝ)
    (P : Finset (Finset (Fin N)))
    (hcard : P.card = r) (hne : ∀ A ∈ P, A.Nonempty)
    (hdisj : (P : Set (Finset (Fin N))).PairwiseDisjoint id)
    (hunion : P.biUnion id = Finset.univ) :
    IsTverbergPartition (fun _ : Fin N => p) r P := by
  refine ⟨hcard, hne, hdisj, hunion, p, fun A hA => ?_⟩
  obtain ⟨i, hi⟩ := hne A hA
  exact subset_convexHull ℝ _ ⟨i, hi, rfl⟩

/-- **Sierksma's conjecture in dimension $d = 1$.**
For every $r \ge 2$, any configuration of $2r - 1$ labeled points on $\mathbb{R}$ admits at least
$(r - 1)!$ unordered Tverberg $r$-partitions. -/
@[category research solved, AMS 5 52]
theorem sierksma_conjecture_dim_one (r : ℕ) (hr : 2 ≤ r)
    (x : Fin ((r - 1) * (1 + 1) + 1) → Fin 1 → ℝ) :
    ((r - 1).factorial) ^ 1 ≤ tverbergPartitionCount x r := by
  sorry

/-- Sharpness sanity check for $d = 1, r = 2$: the configuration $(0, 1, 2)$ on $\mathbb{R}$ has
exactly one Tverberg $2$-partition, matching $((2 - 1)!)^1 = 1$. -/
@[category test, AMS 5 52]
theorem sierksma_sharp_d1_r2 :
    tverbergPartitionCount (fun i : Fin 3 => (fun _ : Fin 1 => (i.1 : ℝ))) 2 = 1 := by
  sorry

end SierksmaConjecture
