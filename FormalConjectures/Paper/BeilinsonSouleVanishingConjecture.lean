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
# The Beilinson--Soulé vanishing conjecture

Let $X$ be a smooth variety over a field, and write $H^{p,q}_{\mathcal{M}}(X,\mathbb{Z})$ for its
motivic cohomology in cohomological degree $p$ and weight $q$. Bloch's higher Chow groups give
$H^{p,q}_{\mathcal{M}}(X,\mathbb{Z}) \cong \mathrm{CH}^q(X, 2q-p)$.

The weak Beilinson--Soulé conjecture asserts that these groups vanish for $p < 0$. The strong
conjecture asserts the further vanishing for $p \le 0$ and $q > 0$. The bidegree $(0,0)$ is
excluded from the strong range because $H^{0,0}_{\mathcal{M}}(X,\mathbb{Z}) \cong
\mathbb{Z}^{\pi_0(X)}$ for nonempty $X$.

The vanishing is known in weights $q \le 1$, and for finite fields, number fields, and function
fields of curves over finite fields. It remains open for a general field, already for
$\operatorname{Spec} F$.

*References:*
- [Beĭ85] A. A. Beilinson, *Higher regulators and values of $L$-functions*, J. Soviet Math.
  **30** (1985), 2036–2070.
- [Sou85] C. Soulé, *Opérations en $K$-théorie algébrique*, Canad. J. Math. **37** (1985),
  488–550.
- [Lev93] M. Levine, *Tate motives and the vanishing conjectures for algebraic $K$-theory*,
  Algebraic $K$-theory and algebraic topology, NATO ASI Series, 1993, 167–188.
- [Kah05] B. Kahn, *Algebraic $K$-theory, algebraic cycles and arithmetic geometry*, Handbook of
  $K$-theory, Springer, 2005, 351–428.
-/

@[expose] public section

open TensorProduct

namespace BeilinsonSouleVanishingConjecture

/-- Motivic cohomology data of a smooth variety over a field, including the known vanishing in
weights at most $1$. -/
structure MotivicCohomologyData where
  /-- Whether the underlying variety is nonempty. -/
  nonempty : Bool
  /-- Integral motivic cohomology in degree `p` and weight `q`. -/
  H : ℤ → ℤ → Type
  [addCommGroup : ∀ p q, AddCommGroup (H p q)]
  vanishing_neg_weight : ∀ p q, q < 0 → Subsingleton (H p q)
  vanishing_weight_zero : ∀ p, p ≠ 0 → Subsingleton (H p 0)
  vanishing_weight_one : ∀ p, p ≤ 0 → Subsingleton (H p 1)
  h00_nontrivial : nonempty = true → ¬ Subsingleton (H 0 0)

attribute [instance] MotivicCohomologyData.addCommGroup

/-- The weak Beilinson--Soulé vanishing range: degree $p < 0$. -/
def SatisfiesWeakBeilinsonSoule (X : MotivicCohomologyData) : Prop :=
  ∀ p q : ℤ, p < 0 → Subsingleton (X.H p q)

/-- The strong Beilinson--Soulé vanishing range: degree $p \le 0$ and weight $q > 0$. -/
def SatisfiesStrongBeilinsonSoule (X : MotivicCohomologyData) : Prop :=
  ∀ p q : ℤ, p ≤ 0 → 0 < q → Subsingleton (X.H p q)

/-- Bloch's higher Chow index $n = 2q - p$. -/
def blochIndex (p q : ℤ) : ℤ :=
  2 * q - p

/-- The strong vanishing conjecture implies the weak one, using the known vanishing in weights
at most $0$. -/
@[category test, AMS 14 19]
theorem strong_implies_weak (X : MotivicCohomologyData)
    (hstrong : SatisfiesStrongBeilinsonSoule X) :
    SatisfiesWeakBeilinsonSoule X := by
  intro p q hp
  by_cases hq : 0 < q
  · exact hstrong p q (le_of_lt hp) hq
  · have hq' : q ≤ 0 := le_of_not_gt hq
    rcases lt_or_eq_of_le hq' with hneg | hzero
    · exact X.vanishing_neg_weight p q hneg
    · subst hzero
      exact X.vanishing_weight_zero p (ne_of_lt hp)

/-- In weights at most $1$, motivic cohomology vanishes for $p \le 0$ away from bidegree
$(0,0)$. -/
@[category test, AMS 14 19]
theorem vanishing_low_weights (X : MotivicCohomologyData) {p q : ℤ}
    (hq : q ≤ 1) (hp : p ≤ 0) (hne : (p, q) ≠ (0, 0)) :
    Subsingleton (X.H p q) := by
  rcases lt_trichotomy q 0 with hneg | hzero | hpos
  · exact X.vanishing_neg_weight p q hneg
  · subst hzero
    have hp0 : p ≠ 0 := by
      intro hpz
      exact hne (by simp [hpz])
    exact X.vanishing_weight_zero p hp0
  · have hq1 : q = 1 := by omega
    subst hq1
    exact X.vanishing_weight_one p hp

/-- The inequality $2q \le 2q - p$ is equivalent to $p \le 0$. -/
@[category test, AMS 14 19]
theorem blochIndex_ge_two_mul_iff (p q : ℤ) : 2 * q ≤ blochIndex p q ↔ p ≤ 0 := by
  dsimp [blochIndex]
  omega

/-- Vanishing of an integral motivic cohomology group implies vanishing after tensoring with
$\mathbb{Q}$. -/
@[category test, AMS 14 19]
theorem beilinson_soule_rational_of_integral (X : MotivicCohomologyData) (p q : ℤ)
    (h : Subsingleton (X.H p q)) :
    Subsingleton (X.H p q ⊗[ℤ] ℚ) := by
  have := h
  infer_instance

/-- For a nonempty variety, $H^{0,0}_{\mathcal{M}}(X,\mathbb{Z})$ is nontrivial. -/
@[category test, AMS 14 19]
theorem h00_not_subsingleton (X : MotivicCohomologyData) (hX : X.nonempty = true) :
    ¬ Subsingleton (X.H 0 0) :=
  X.h00_nontrivial hX

/--
The weak Beilinson--Soulé vanishing conjecture. For every smooth variety over a field,
motivic cohomology vanishes in negative cohomological degree.
-/
@[category research open, AMS 14 19]
theorem beilinson_soule_weak_conjecture (X : MotivicCohomologyData) :
    SatisfiesWeakBeilinsonSoule X := by
  sorry

/--
The strong Beilinson--Soulé vanishing conjecture. For every smooth variety over a field,
motivic cohomology vanishes for $p \le 0$ and $q > 0$.
-/
@[category research open, AMS 14 19]
theorem beilinson_soule_strong_conjecture (X : MotivicCohomologyData) :
    SatisfiesStrongBeilinsonSoule X := by
  sorry

end BeilinsonSouleVanishingConjecture
