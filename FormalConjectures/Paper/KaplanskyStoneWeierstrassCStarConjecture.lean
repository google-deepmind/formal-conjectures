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
# Kaplansky's Non-Commutative Stone–Weierstrass Conjecture

Let $A$ be a unital $C^*$-algebra and let $B \subseteq A$ be a norm-closed unital $*$-subalgebra.
A state of $A$ is a positive linear functional $\varphi$ with $\varphi(1) = 1$. The pure states
are the extreme points of the convex set of states. Kaplansky asked whether $B = A$ whenever
$B$ separates the pure states of $A$.

If $A$ is commutative, pure states are the characters of $A$, and the claim is the classical
Stone–Weierstrass theorem. Kaplansky proved the non-commutative statement for type I algebras.
Glimm proved that $B = A$ if $B$ separates the weak-$*$ closure of the pure states. Akemann and
Anderson surveyed the problem and the partial results available by 1982.

A November 2026 preprint of Teng Zhang claims that $B = A$ whenever $B$ or the quotient Banach
space $A/B$ is separable, which would settle the separable case. The general non-separable case
remains open, and the statement below is the conjecture for an arbitrary unital $C^*$-algebra.

*References:*
- I. Kaplansky, *The structure of certain operator algebras*, Trans. Amer. Math. Soc.
  **70** (1951), 219–255.
- J. Glimm, *A Stone–Weierstrass theorem for $C^*$-algebras*, Ann. of Math. (2) **72** (1960),
  216–244.
- C. A. Akemann and J. Anderson, *The Stone–Weierstrass problem for $C^*$-algebras*, in
  *Invariant Subspaces and Other Topics*, Operator Theory: Advances and Applications, vol. 6,
  Birkhäuser, 1982, 15–32.
- T. Zhang, *On the Stone–Weierstrass problem*, preprint, 28 November 2026.
-/

@[expose] public section

namespace KaplanskyStoneWeierstrassCStarConjecture

variable {A : Type*} [NormedRing A] [StarRing A] [CStarRing A] [NormedAlgebra ℂ A]
  [StarModule ℂ A] [CompleteSpace A]

/-- States of a unital $C^*$-algebra: bounded linear functionals $\varphi$ with $\varphi(1) = 1$
and $\varphi(a^*a) \ge 0$. Positive functionals on $C^*$-algebras are automatically continuous,
so it is equivalent to define states as elements of `A →L[ℂ] ℂ`. -/
def StateSpace (A : Type*) [NormedRing A] [StarRing A] [CStarRing A] [NormedAlgebra ℂ A]
    [StarModule ℂ A] [CompleteSpace A] : Set (A →L[ℂ] ℂ) :=
  { f | f 1 = 1 ∧ ∀ a : A, 0 ≤ (f (star a * a)).re ∧ (f (star a * a)).im = 0 }

/-- Pure states are the extreme points of the state space. -/
noncomputable def PureStateSpace (A : Type*) [NormedRing A] [StarRing A] [CStarRing A]
    [NormedAlgebra ℂ A] [StarModule ℂ A] [CompleteSpace A] : Set (A →L[ℂ] ℂ) :=
  (StateSpace A).extremePoints ℝ

/-- A $*$-subalgebra separates pure states when distinct pure states have distinct restrictions
to the subalgebra. -/
def SeparatesPureStates (B : StarSubalgebra ℂ A) : Prop :=
  ∀ φ ∈ PureStateSpace A, ∀ ψ ∈ PureStateSpace A, (∀ b ∈ B, φ b = ψ b) → φ = ψ

/-- The state space is convex. -/
@[category test, AMS 46]
theorem stateSpace_convex : Convex ℝ (StateSpace A) := by
  rw [convex_iff_add_mem]
  intro f hf g hg a b ha hb hab
  obtain ⟨hf1, hfpos⟩ := hf
  obtain ⟨hg1, hgpos⟩ := hg
  constructor
  · simp [hf1, hg1]
    exact_mod_cast hab
  · intro x
    have hf' := hfpos x
    have hg' := hgpos x
    constructor
    · have hre : ((a • f + b • g) (star x * x)).re =
          a * (f (star x * x)).re + b * (g (star x * x)).re := by
        simp [Complex.add_re, Complex.mul_re]
      rw [hre]
      exact add_nonneg (mul_nonneg ha hf'.1) (mul_nonneg hb hg'.1)
    · have him : ((a • f + b • g) (star x * x)).im =
          a * (f (star x * x)).im + b * (g (star x * x)).im := by
        simp [Complex.add_im, Complex.mul_im]
      rw [him, hf'.2, hg'.2]
      simp

/-- The whole algebra separates pure states. -/
@[category test, AMS 46]
theorem separatesPureStates_top : SeparatesPureStates (⊤ : StarSubalgebra ℂ A) := by
  intro φ _ ψ _ h
  ext x
  exact h x (StarSubalgebra.mem_top)

/-- Every pure state is a state. -/
@[category test, AMS 46]
theorem pureStateSpace_subset_stateSpace : PureStateSpace A ⊆ StateSpace A :=
  extremePoints_subset

/-- Every unital $*$-subalgebra of $\mathbb{C}$ is all of $\mathbb{C}$, so the conjecture holds
for $\mathbb{C}$. -/
@[category test, AMS 46]
theorem kaplansky_stone_weierstrass_complex (B : StarSubalgebra ℂ ℂ) : B = ⊤ := by
  rw [StarSubalgebra.eq_top_iff]
  intro z
  simpa using StarSubalgebra.algebraMap_mem B z

/-- **Kaplansky's non-commutative Stone–Weierstrass conjecture.** If a norm-closed unital
$*$-subalgebra of a unital $C^*$-algebra separates pure states, then it is the whole algebra. -/
@[category research open, AMS 46]
theorem kaplansky_stone_weierstrass_cstar_conjecture
    (B : StarSubalgebra ℂ A) (hB : IsClosed (B : Set A)) (hsep : SeparatesPureStates B) :
    B = ⊤ := by
  sorry

end KaplanskyStoneWeierstrassCStarConjecture
