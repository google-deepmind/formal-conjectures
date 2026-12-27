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
# Conjecture 20.85

by G. Rosenberger, L. Wienke

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 20.85.

- B. Fine, A. Moldenhauer, G. Rosenberger, and L. Wienke, *Topics in Infinite Group Theory:
  Nielsen Methods, Covering Spaces, and Hyperbolic Groups*, De Gruyter, Berlin, 2021.
-/

@[expose] public section

namespace Kourovka.«20.85»

/-- An element $\omega \in G$ is *primitive* if it belongs to some free basis of $G$, in the
sense of Mathlib's `FreeGroupBasis`. This is the free-basis convention: in an infinite cyclic free
group only the two generators $x$ and $x^{-1}$ are primitive, whereas inclusion-minimal generating
systems such as $\{x^2, x^3\}$ would also count $x^2$. -/
def IsPrimitive {G : Type*} [Group G] (ω : G) : Prop :=
  ∃ (ι : Type) (b : FreeGroupBasis ι G) (i : ι), b.repr.symm (FreeGroup.of i) = ω

/-- An element $\omega$ of a free group $F$ is *almost primitive* if it is not primitive in $F$,
yet is primitive in every finitely generated proper subgroup of $F$ containing $\omega$. -/
def IsAlmostPrimitive {α : Type*} (ω : FreeGroup α) : Prop :=
  ¬ IsPrimitive ω ∧
  ∀ H : Subgroup (FreeGroup α), H.FG → H ≠ ⊤ → (hω : ω ∈ H) →
    IsPrimitive (⟨ω, hω⟩ : H)

/-- An element $\omega$ of a free group $F$ is *tame almost primitive* if it is almost primitive
and whenever $\omega^\alpha \in H$ for a subgroup $H \le F$ with $\alpha \ge 1$ minimal, either
$\omega^\alpha$ is primitive in $H$ or $[F : H] = \alpha$. -/
def IsTameAlmostPrimitive {α : Type*} (ω : FreeGroup α) : Prop :=
  IsAlmostPrimitive ω ∧
  ∀ (H : Subgroup (FreeGroup α)) (k : ℕ), 1 ≤ k →
    (hk : ω ^ k ∈ H) →
    (∀ j : ℕ, 1 ≤ j → j < k → ω ^ j ∉ H) →
    IsPrimitive (⟨ω ^ k, hk⟩ : H) ∨ H.index = k

/-- The commutator word $u_g = [a_1, b_1][a_2, b_2] \cdots [a_g, b_g]$ in the free group on
$a_1, b_1, \dots, a_g, b_g$. -/
def orientableSurfaceWord (g : ℕ) : FreeGroup (Fin g ⊕ Fin g) :=
  (List.finRange g).foldl
    (fun acc i =>
      let a : FreeGroup (Fin g ⊕ Fin g) := FreeGroup.of (Sum.inl i)
      let b : FreeGroup (Fin g ⊕ Fin g) := FreeGroup.of (Sum.inr i)
      acc * (a * b * a⁻¹ * b⁻¹)) 1

/-- The square-product word $v_p = c_1^2 c_2^2 \cdots c_p^2$ in the free group on
$c_1, \dots, c_p$. -/
def nonOrientableSurfaceWord (p : ℕ) : FreeGroup (Fin p) :=
  (List.finRange p).foldl (fun acc i => acc * (FreeGroup.of i) ^ 2) 1

/-- The product $u_g v_p$ in the free group on $a_1, b_1, \dots, a_g, b_g, c_1, \dots, c_p$. -/
def mixedSurfaceWord (g p : ℕ) : FreeGroup ((Fin g ⊕ Fin g) ⊕ Fin p) :=
  FreeGroup.map Sum.inl (orientableSurfaceWord g) *
  FreeGroup.map Sum.inr (nonOrientableSurfaceWord p)

/-- An element $\omega$ of a free group $F$ is one of the known tame almost primitive surface
words $u_g$ ($g \ge 1$), $v_p$ ($p \ge 2$), or $u_g v_p$ ($g \ge 1$, $p \ge 2$) up to group
isomorphism. -/
def IsKnownSurfaceWord {α : Type*} (ω : FreeGroup α) : Prop :=
  (∃ g : ℕ, 1 ≤ g ∧ ∃ e : FreeGroup (Fin g ⊕ Fin g) ≃* FreeGroup α,
    e (orientableSurfaceWord g) = ω) ∨
  (∃ p : ℕ, 2 ≤ p ∧ ∃ e : FreeGroup (Fin p) ≃* FreeGroup α,
    e (nonOrientableSurfaceWord p) = ω) ∨
  (∃ g p : ℕ, 1 ≤ g ∧ 2 ≤ p ∧ ∃ e : FreeGroup ((Fin g ⊕ Fin g) ⊕ Fin p) ≃* FreeGroup α,
    e (mixedSurfaceWord g p) = ω)

/--
Are there tame almost primitive elements in free groups other than
$u = [a_1, b_1][a_2, b_2] \cdots [a_g, b_g]$ ($g \ge 1$),
$v = c_1^2 \cdots c_p^2$ ($p \ge 2$), and their product $uv$ in the free group on
$a_1, b_1, \dots, a_g, b_g, c_1, \dots, c_p$?

Following the classification question in the book cited by the Notebook, the question is restricted
to free groups of finite rank at least $2$, and primitivity means membership in a free basis. The
rank restriction excludes the rank-zero witness in $\operatorname{FreeGroup}(\emptyset)$, and all
three listed surface families have rank at least two.

The answer is negative in this setting. Nilradical's
[classification](https://nilradical.ai/results/kourovka-20-85/),
via its pinned theorem `K2085.classification`, uses the free-basis convention in finite rank at
least two and shows that every tame almost primitive element is one of the listed surface words.
The statement is recorded here in negated form.
-/
@[category research solved, question, AMS 20]
theorem kourovka_20_85 :
    ¬ (∃ (α : Type) (_ : Finite α), 2 ≤ Nat.card α ∧ ∃ (ω : FreeGroup α),
        IsTameAlmostPrimitive ω ∧ ¬ IsKnownSurfaceWord ω ) := by
  sorry

end Kourovka.«20.85»
