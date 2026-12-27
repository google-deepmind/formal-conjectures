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
# Mathoverflow 390585: Rational points on towers of surfaces

Take infinitely many polynomials $p_k(X, Y) \in \mathbb{Q}[X, Y]$ and let $S_n$ be the surface
given by $p_1(X, Y) = Z_1^2, \ldots, p_n(X, Y) = Z_n^2$. Assume that no $p_k$ equals the product
of any previous $p_j$ up to squares, so that $S_n \to S_{n-1}$ is indeed a quadratic cover. Is it
possible for all $S_n$ to have a Zariski dense set of rational points?

The post writes $p_k(X, Y) \in \mathbb{Q}[X]$, which is read as $\mathbb{Q}[X, Y]$. We interpret
"the product of any previous $p_j$ up to squares" as: $p_k$ times a square equals a product of
some of the earlier $p_j$ (possibly none, so squares themselves are excluded) times a square,
with the square factors nonzero polynomials. The rational points of $S_n$ are Zariski dense in
$S_n$ when every polynomial over $\mathbb{Q}$ that vanishes at all rational points of $S_n$
vanishes at every point of $S_n$ over the algebraic closure of $\mathbb{Q}$.

*References:*
- [mathoverflow/390585](https://mathoverflow.net/questions/390585)
-/

@[expose] public section

namespace Mathoverflow390585

open MvPolynomial

/-- $p_k$ equals a product of some earlier $p_j$ up to squares in $\mathbb{Q}[X, Y]$. -/
def IsProductOfPreviousUpToSquares (p : ℕ → MvPolynomial (Fin 2) ℚ) (k : ℕ) : Prop :=
  ∃ s : Finset ℕ, (∀ j ∈ s, j < k) ∧
    ∃ a b : MvPolynomial (Fin 2) ℚ, a ≠ 0 ∧ b ≠ 0 ∧
    p k * a ^ 2 = (∏ j ∈ s, p j) * b ^ 2

/-- The coordinates $(X, Y)$ of a point of the ambient affine space of $S_n$. -/
def xy {n : ℕ} {R : Type*} (x : Fin (n + 2) → R) : Fin 2 → R :=
  fun i ↦ x ⟨i.1, by omega⟩

/-- The rational points of $S_n : p_1(X, Y) = Z_1^2, \ldots, p_n(X, Y) = Z_n^2$. -/
def RatPoints (p : ℕ → MvPolynomial (Fin 2) ℚ) (n : ℕ) : Set (Fin (n + 2) → ℚ) :=
  {x | ∀ i : Fin n, eval (xy x) (p i.1) = x ⟨i.1 + 2, by omega⟩ ^ 2}

/-- The rational points of $S_n$ are Zariski dense in $S_n$: every rational polynomial that
vanishes at all of them vanishes at every point of $S_n$ over $\overline{\mathbb{Q}}$. -/
def RatPointsDense (p : ℕ → MvPolynomial (Fin 2) ℚ) (n : ℕ) : Prop :=
  ∀ g : MvPolynomial (Fin (n + 2)) ℚ, (∀ x ∈ RatPoints p n, eval x g = 0) →
    ∀ y : Fin (n + 2) → AlgebraicClosure ℚ,
      (∀ i : Fin n, eval (xy y) ((p i.1).map (algebraMap ℚ (AlgebraicClosure ℚ))) =
        y ⟨i.1 + 2, by omega⟩ ^ 2) →
      eval y (g.map (algebraMap ℚ (AlgebraicClosure ℚ))) = 0

/-- Is there a sequence of polynomials $p_k(X, Y) \in \mathbb{Q}[X, Y]$ such that no $p_k$ is a
product of earlier ones up to squares, and every surface $S_n$ has Zariski dense rational
points? -/
@[category research open, question, AMS 11 14]
theorem mathoverflow_390585 :
    ∃ p : ℕ → MvPolynomial (Fin 2) ℚ,
      (∀ k : ℕ, ¬ IsProductOfPreviousUpToSquares p k) ∧
        ∀ n : ℕ, RatPointsDense p n := by
  sorry

end Mathoverflow390585
