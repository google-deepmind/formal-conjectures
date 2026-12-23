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
# Pugh's $C^2$ closing lemma on the $2$-torus

Let $F$ be a $C^2$ diffeomorphism of the $2$-torus $\mathbb{T}^2 = \mathbb{R}^2/\mathbb{Z}^2$ that is
isotopic to the identity. Such a map lifts to a $\mathbb{Z}^2$-equivariant $C^2$ diffeomorphism of
$\mathbb{R}^2$. A point is non-wandering when every neighbourhood returns to itself under some
positive iterate. The $C^2$ closing lemma asks whether every non-wandering point can be made
periodic by an arbitrarily small $C^2$ perturbation.

Pugh proved the closing lemma in the $C^1$ topology. Smale recorded the higher-regularity problem
as Problem 10. The $C^2$ case on $\mathbb{T}^2$ remains open. Related Hamiltonian and geodesic
settings have both obstructions and partial positive results, including recent work of Irie and
of Xue.

*References:*
- [Pug67a] C. C. Pugh, *The closing lemma*, Amer. J. Math. **89** (1967), 956–1009.
- [Pug67b] C. C. Pugh, *An improved closing lemma and a general density theorem*, Amer. J. Math.
  **89** (1967), 1010–1021.
- [Sma98] S. Smale, *Mathematical problems for the next century*, Math. Intelligencer **20**
  (1998), 7–15, Problem 10.
- [Iri26] K. Irie, *Strong closing lemmas in Hamiltonian dynamics*, Proc. ICM 2026.
- [Xue26] J. Xue, *Closing lemma and KAM normal form*, Acta Math. Sin. **42** (2026), 541–567.

*AMS classification:* 37C20, 37C25.
-/

@[expose] public section

open scoped ContDiff

namespace PughC2ClosingLemmaTorus

/-- The plane, used as the universal cover of the $2$-torus. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The real vector associated with an integer vector. -/
def intShift (m : Fin 2 → ℤ) : Plane :=
  WithLp.toLp 2 fun i => (m i : ℝ)

/-- A lift of a $C^2$ diffeomorphism of $\mathbb{T}^2$ that is isotopic to the identity. -/
structure IsPeriodicC2DiffeoLift (F : Plane → Plane) : Prop where
  bijective : Function.Bijective F
  contDiff : ContDiff ℝ 2 F
  inv_contDiff : ContDiff ℝ 2 (Function.invFun F)
  periodic : ∀ (x : Plane) (m : Fin 2 → ℤ), F (x + intShift m) = F x + intShift m

/-- $G$ is $\varepsilon$-close to $F$ in the $C^2$ topology. -/
def IsC2Close (ε : ℝ) (F G : Plane → Plane) : Prop :=
  ∀ x : Plane,
    ‖F x - G x‖ < ε ∧
      ‖fderiv ℝ F x - fderiv ℝ G x‖ < ε ∧
        ‖fderiv ℝ (fderiv ℝ F) x - fderiv ℝ (fderiv ℝ G) x‖ < ε

/-- $x$ is non-wandering for $F$ modulo $\mathbb{Z}^2$. -/
def IsNonWandering (F : Plane → Plane) (x : Plane) : Prop :=
  ∀ δ > 0, ∃ y : Plane, ∃ n : ℕ, ∃ m : Fin 2 → ℤ,
    1 ≤ n ∧ ‖y - x‖ < δ ∧ ‖F^[n] y - (x + intShift m)‖ < δ

/-- $x$ is periodic for $G$ modulo $\mathbb{Z}^2$. -/
def IsPeriodicMod (G : Plane → Plane) (x : Plane) : Prop :=
  ∃ n : ℕ, ∃ m : Fin 2 → ℤ, 1 ≤ n ∧ G^[n] x = x + intShift m

/-- Translation of the plane by a fixed vector. -/
def translation (v : Plane) : Plane → Plane :=
  fun x => x + v

/-- The identity is a $\mathbb{Z}^2$-equivariant $C^2$ diffeomorphism lift. -/
@[category test, AMS 37]
theorem idLift_isPeriodicC2Diffeo : IsPeriodicC2DiffeoLift id := by
  refine ⟨Function.bijective_id, contDiff_id, ?_, ?_⟩
  · have hinv : Function.invFun (id : Plane → Plane) = id :=
      funext fun x => Function.leftInverse_invFun Function.injective_id x
    rw [hinv]
    exact contDiff_id
  · intro x m
    simp

/-- Every map is $C^2$-close to itself for every positive $\varepsilon$. -/
@[category test, AMS 37]
theorem isC2Close_refl {ε : ℝ} (hε : 0 < ε) (F : Plane → Plane) : IsC2Close ε F F := by
  intro x
  refine ⟨?_, ?_, ?_⟩
  · simp [hε]
  · simp [hε]
  · have hsub :
        fderiv ℝ (fderiv ℝ F) x - fderiv ℝ (fderiv ℝ F) x = 0 := by
      ext v w
      simp
    rw [hsub]
    have hn : ‖(0 : Plane →L[ℝ] Plane →L[ℝ] Plane)‖ ≤ 0 :=
      ContinuousLinearMap.opNorm_le_bound _ le_rfl fun x => by simp
    exact lt_of_le_of_lt hn hε

/-- $C^2$-closeness is symmetric. -/
@[category test, AMS 37]
theorem isC2Close_symm {ε : ℝ} {F G : Plane → Plane} (h : IsC2Close ε F G) :
    IsC2Close ε G F := by
  intro x
  obtain ⟨h0, h1, h2⟩ := h x
  refine ⟨?_, ?_, ?_⟩
  · rwa [norm_sub_rev]
  · rwa [norm_sub_rev]
  · rw [norm_sub_rev (fderiv ℝ (fderiv ℝ G) x)]
    exact h2

/-- Every periodic point modulo $\mathbb{Z}^2$ is non-wandering modulo $\mathbb{Z}^2$. -/
@[category test, AMS 37]
theorem periodic_imp_nonWandering {F : Plane → Plane} {x : Plane} (h : IsPeriodicMod F x) :
    IsNonWandering F x := by
  obtain ⟨n, m, hn, hper⟩ := h
  intro δ hδ
  refine ⟨x, n, m, hn, ?_, ?_⟩
  · simpa using hδ
  · simp [hper, hδ]

/-- Every translation of $\mathbb{T}^2$ can be approximated in $C^2$ by a rational translation,
for which every point is periodic modulo $\mathbb{Z}^2$. -/
@[category test, AMS 37]
theorem rationalTranslation_closing (v : Plane) {ε : ℝ} (hε : 0 < ε) :
    ∃ w : Plane, IsC2Close ε (translation v) (translation w) ∧
      ∀ x : Plane, IsPeriodicMod (translation w) x := by
  sorry

/--
Does the $C^2$ closing lemma hold on the $2$-torus for diffeomorphisms isotopic to the
identity? For every $\mathbb{Z}^2$-equivariant $C^2$
diffeomorphism lift $F$, every non-wandering point $x$ modulo $\mathbb{Z}^2$, and every
$\varepsilon > 0$, does there exist a $\mathbb{Z}^2$-equivariant $C^2$ diffeomorphism lift $G$ that is
$\varepsilon$-close to $F$ in $C^2$ and for which $x$ is periodic modulo $\mathbb{Z}^2$?
-/
@[category research open, question, AMS 37]
theorem pugh_c2_closing_lemma_torus :
    ∀ F : Plane → Plane, IsPeriodicC2DiffeoLift F →
      ∀ x : Plane, IsNonWandering F x →
        ∀ ε > 0, ∃ G : Plane → Plane, IsPeriodicC2DiffeoLift G ∧ IsC2Close ε F G ∧
          IsPeriodicMod G x := by
  sorry

end PughC2ClosingLemmaTorus
