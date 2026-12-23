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
- J. Fujimoto and S. Takahasi, *The Stone–Weierstrass problem for $C^*$-algebras* (Conjecture 1),
  [Arch. Math. **53** (1989), 219–223](https://gdz.sub.uni-goettingen.de/fulltext/PPN365956996_0053/00000219?_format=xml).
- T. Zhang, *On the Stone–Weierstrass problem*, preprint, 28 November 2026,
  [Problem 1.1 and Theorem 1.2](https://hexagonmath.org/pdf/2611.01252v1).
-/

@[expose] public section

namespace KaplanskyStoneWeierstrassCStarConjecture

open CStarAlgebra

variable {A : Type*} [CStarAlgebra A]

/-- A $*$-subalgebra separates pure states when distinct pure states have distinct restrictions
to the subalgebra. -/
def SeparatesPureStates (B : StarSubalgebra ℂ A) : Prop :=
  ∀ φ ∈ PureStateSpace A, ∀ ψ ∈ PureStateSpace A, (∀ b ∈ B, φ b = ψ b) → φ = ψ

/-- The whole algebra separates pure states. -/
@[category test, AMS 46]
theorem separatesPureStates_top : SeparatesPureStates (⊤ : StarSubalgebra ℂ A) := by
  intro φ _ ψ _ h
  ext a
  exact h a trivial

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
