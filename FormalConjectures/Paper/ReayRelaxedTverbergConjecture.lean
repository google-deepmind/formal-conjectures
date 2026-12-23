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
# Reay's relaxed Tverberg conjecture (1979)

Tverberg's theorem says that any $(r - 1)(d + 1) + 1$ points in $\mathbb{R}^d$ admit a
partition into $r$ parts whose convex hulls have a common point. Reay asked whether the
same number of points is still required if one only asks that every two of the $r$ convex
hulls intersect. Equivalently, he conjectured that there exists a configuration of
$(r - 1)(d + 1)$ points in $\mathbb{R}^d$ such that every partition into $r$ parts has two
parts with disjoint convex hulls.

The conjecture is known for $d \le 2$, for $r = 2$, and in several further ranges proved
by Perles and Sigron. The general case remains open.

*References:*
* J. R. Reay, *Several generalizations of Tverberg's theorem*,
  Israel J. Math. **34** (1979), 238–244.
  [doi:10.1007/BF02760885](https://doi.org/10.1007/BF02760885)
* M. A. Perles and M. Sigron, *Some variations of Tverberg's theorem*,
  [arXiv:0710.4668](https://arxiv.org/abs/0710.4668)
* J. A. De Loera, X. Goaoc, F. Meunier, and N. Mustafa,
  *The discrete yet ubiquitous theorems of Carathéodory, Helly, Sperner, Tucker, and Tverberg*,
  Bull. Amer. Math. Soc. **56** (2019), 415–511,
  [arXiv:1706.05975](https://arxiv.org/abs/1706.05975).
* I. Bárány and P. Soberón, *Tverberg's theorem is 50 years old: a survey*,
  Bull. Amer. Math. Soc. **55** (2018), 459–492,
  [arXiv:1712.06119](https://arxiv.org/abs/1712.06119), §4.3.
-/

@[expose] public section

namespace ReayRelaxedTverbergConjecture

/-- The points of the part labelled `i` by an `r`-colouring `f` of a configuration `C`. -/
def partPoints {n r d : ℕ} (C : Fin n → EuclideanSpace ℝ (Fin d)) (f : Fin n → Fin r)
    (i : Fin r) : Set (EuclideanSpace ℝ (Fin d)) :=
  C '' {j | f j = i}

/--
**Reay's relaxed Tverberg conjecture (1979).**

For every $d \ge 1$ and $r \ge 2$ there exist $(r - 1)(d + 1)$ points in $\mathbb{R}^d$
such that every partition of those points into $r$ parts has two parts whose convex hulls
are disjoint.
-/
@[category research open, AMS 52]
theorem reay_relaxed_tverberg_conjecture {d r : ℕ} (hd : 1 ≤ d) (hr : 2 ≤ r) :
    ∃ C : Fin ((r - 1) * (d + 1)) → EuclideanSpace ℝ (Fin d),
      ∀ f : Fin ((r - 1) * (d + 1)) → Fin r,
        ∃ i k : Fin r, i ≠ k ∧
          Disjoint (convexHull ℝ (partPoints C f i)) (convexHull ℝ (partPoints C f k)) := by
  sorry

/-- The case $r = 2$ of Reay's conjecture holds for every $d \ge 1$ (realized by the
$d + 1$ vertices of a simplex in $\mathbb{R}^d$). -/
@[category research solved, AMS 52]
theorem reay_relaxed_tverberg_conjecture.variants.two {d : ℕ} (hd : 1 ≤ d) :
    ∃ C : Fin (d + 1) → EuclideanSpace ℝ (Fin d),
      ∀ f : Fin (d + 1) → Fin 2,
        ∃ i k : Fin 2, i ≠ k ∧
          Disjoint (convexHull ℝ (partPoints C f i)) (convexHull ℝ (partPoints C f k)) := by
  sorry

/-- The one-dimensional case $d = 1$ of Reay's conjecture holds for every $r \ge 2$. -/
@[category research solved, AMS 52]
theorem reay_relaxed_tverberg_conjecture.variants.dim_one {r : ℕ} (hr : 2 ≤ r) :
    ∃ C : Fin ((r - 1) * 2) → EuclideanSpace ℝ (Fin 1),
      ∀ f : Fin ((r - 1) * 2) → Fin r,
        ∃ i k : Fin r, i ≠ k ∧
          Disjoint (convexHull ℝ (partPoints C f i)) (convexHull ℝ (partPoints C f k)) := by
  sorry

/-- The empty set has empty convex hull, so an empty part is disjoint from every other hull. -/
@[category test, AMS 52]
theorem convexHull_partPoints_empty {n r d : ℕ} (C : Fin n → EuclideanSpace ℝ (Fin d))
    (f : Fin n → Fin r) {i : Fin r} (hi : ∀ j, f j ≠ i) :
    convexHull ℝ (partPoints C f i) = ∅ := by
  have hpart : partPoints C f i = ∅ := by
    ext x
    constructor
    · rintro ⟨j, hj, _⟩
      exact (hi j hj).elim
    · intro hx
      exact hx.elim
  simp [hpart]

/-- A common intersection point of all part hulls implies that every pair of part hulls
intersects. Pairwise intersection is therefore weaker than an $r$-wise Tverberg partition. -/
@[category test, AMS 52]
theorem pairwise_of_common_intersection {n r d : ℕ}
    (C : Fin n → EuclideanSpace ℝ (Fin d)) (f : Fin n → Fin r)
    (h : ∃ x, ∀ i : Fin r, x ∈ convexHull ℝ (partPoints C f i)) :
    ∀ i k : Fin r, ¬ Disjoint (convexHull ℝ (partPoints C f i))
      (convexHull ℝ (partPoints C f k)) := by
  obtain ⟨x, hx⟩ := h
  intro i k hdisj
  exact Set.disjoint_left.1 hdisj (hx i) (hx k)

end ReayRelaxedTverbergConjecture
