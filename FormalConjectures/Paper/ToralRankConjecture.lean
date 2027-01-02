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
# Halperin's toral rank conjecture

Halperin conjectured that if an $r$-torus $T^r = (S^1)^r$ acts almost freely and continuously on
a nonempty finite CW complex $X$, then $\dim_{\mathbb{Q}} H_*(X; \mathbb{Q}) \ge 2^r$. Over
$\mathbb{Q}$, the finite-dimensional singular homology and cohomology groups have the same
dimensions, so the total rational Betti number equals $\sum_k \dim_{\mathbb{Q}} H_k(X; \mathbb{Q})$.

The bound is sharp: $T^r$ acts freely on itself and $\dim_{\mathbb{Q}} H_*(T^r; \mathbb{Q}) = 2^r$.
The same total dimension holds for $(S^{2m+1})^r$. The conjecture is known for $r \le 3$, for
hard Lefschetz, Kähler, and co-Kähler manifolds, and for formal orbit spaces. Puppe and
Allday–Puppe proved the linear bound $2r$, and Amann proved $2(r + \lfloor r/3 \rfloor)$. The case
$r \ge 4$ remains open. This statement is distinct from Halperin's conjecture on the collapse of
the rational Serre spectral sequence.

*References:*
* S. Halperin, *Rational homotopy and torus actions*, Aspects of Topology, LMS Lecture Note
  Series 93, Cambridge Univ. Press, 1985, pp. 293–306, Problem 1.4.
* M. Amann, *A bound on the toral rank*, 2012, arXiv:1204.6276.
* M. Amann and L. Kennard, *Positive curvature and rational ellipticity*, 2014.
* M. Franz, *J. Math. Pures Appl.* 173 (2023), 1–31.
-/

@[expose] public section

namespace ToralRankConjecture

/-- The compact torus $T^r = (S^1)^r$. -/
abbrev Torus (r : ℕ) := Fin r → Circle

/-- An action is almost free when every stabilizer is finite. -/
def IsAlmostFreeAction {G X : Type*} [Group G] [MulAction G X] : Prop :=
  ∀ x : X, (MulAction.stabilizer G x : Set G).Finite

/-- The $k$-th rational singular homology group $H_k(X; \mathbb{Q})$ of a topological space $X$,
defined via Mathlib's `AlgebraicTopology.singularHomologyFunctor`. -/
noncomputable def SingularHomologyQ (X : Type) [TopologicalSpace X] (k : ℕ) : ModuleCat.{0} ℚ :=
  ((AlgebraicTopology.singularHomologyFunctor.{0} (ModuleCat.{0} ℚ) k).obj
    (ModuleCat.of ℚ ℚ)).obj (TopCat.of X)

/-- The $k$-th rational Betti number $b_k(X) = \dim_{\mathbb{Q}} H_k(X; \mathbb{Q})$. -/
noncomputable def rationalBetti (X : Type) [TopologicalSpace X] (k : ℕ) : ℕ :=
  Module.finrank ℚ (SingularHomologyQ X k)

/-- The total rational Betti number $\sum_{k \ge 0} b_k(X)$. -/
noncomputable def totalRationalBetti (X : Type) [TopologicalSpace X] : ℕ :=
  ∑ᶠ k : ℕ, rationalBetti X k

/--
**Halperin's toral rank conjecture.**

If an $r$-torus $T^r$ acts continuously and almost freely on a nonempty finite CW complex $X$,
then the total rational singular homology dimension $\sum_k \dim_{\mathbb{Q}} H_k(X; \mathbb{Q})$
is at least $2^r$.
-/
@[category research open, AMS 55 57]
theorem toral_rank_conjecture (X : Type) [TopologicalSpace X] [T2Space X]
    [Topology.CWComplex (Set.univ : Set X)]
    [Topology.RelCWComplex.Finite (Set.univ : Set X)]
    [Nonempty X] (r : ℕ) [MulAction (Torus r) X] [ContinuousSMul (Torus r) X]
    (hAlmostFree : IsAlmostFreeAction (G := Torus r) (X := X)) :
    2 ^ r ≤ totalRationalBetti X := by
  sorry

/-- A free action is almost free. -/
@[category test, AMS 55 57]
theorem free_action_isAlmostFree {G X : Type*} [Group G] [MulAction G X]
    (h : ∀ x : X, MulAction.stabilizer G x = ⊥) : IsAlmostFreeAction (G := G) (X := X) := by
  intro x
  rw [h x]
  simp [Subgroup.coe_bot]

/-- Left multiplication of a torus on itself is almost free. -/
@[category test, AMS 55 57]
theorem left_mul_torus_isAlmostFree (r : ℕ) :
    IsAlmostFreeAction (G := Torus r) (X := Torus r) := by
  refine free_action_isAlmostFree fun x => ?_
  ext g
  constructor
  · intro hg
    have hmul : g * x = x := hg
    have : g = 1 := mul_right_cancel (hmul.trans (one_mul x).symm)
    simp [this]
  · intro hg
    have : g = 1 := by simpa using hg
    simp [this]

/-- The binomial Betti numbers of $T^r$ sum to $2^r$. -/
@[category test, AMS 55 57]
theorem torus_betti_sharpness (r : ℕ) :
    ∑ k ∈ Finset.range (r + 1), Nat.choose r k = 2 ^ r :=
  Nat.sum_range_choose r

/-- The conjectured bound is compatible with products. -/
@[category test, AMS 55 57]
theorem product_betti_lower_bound {r₁ r₂ B₁ B₂ : ℕ}
    (h₁ : 2 ^ r₁ ≤ B₁) (h₂ : 2 ^ r₂ ≤ B₂) : 2 ^ (r₁ + r₂) ≤ B₁ * B₂ := by
  rw [pow_add]
  exact Nat.mul_le_mul h₁ h₂

end ToralRankConjecture
