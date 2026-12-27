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
# Mathoverflow 126066: Symmetric dominance regions surrounding a Gaussian prime

Let $z = a + bi$ be a Gaussian prime on neither the $x$-axis nor the $y$-axis. The dominance
region $D(z)$ is the union of all axis-parallel rectangles that strictly contain $z$ and whose
interior contains no other Gaussian prime. It is described as the largest orthogonally convex
polygon surrounding $z$ that is empty of Gaussian primes, and it may be unbounded.

Is there a Gaussian prime $z = a + bi$ with $a \neq 0$ and $b \neq 0$ such that $D(z)$ is
symmetric about both the vertical line through $z$ and the horizontal line through $z$? The asker
guesses that the answer is yes and notes that a single example would settle it.

*References:*
- [mathoverflow/126066](https://mathoverflow.net/questions/126066).
- [mathoverflow/91423](https://mathoverflow.net/questions/91423).
-/

@[expose] public section

namespace Mathoverflow126066

/-- An axis-parallel open rectangle in the Gaussian integers, with sides parallel to the axes.
Each side may be unbounded, so the bounds range over $\mathbb{Z} \cup \{\pm\infty\}$. -/
def openRectangle (x₀ x₁ y₀ y₁ : WithBot (WithTop ℤ)) : Set GaussianInt :=
  {w | x₀ < (w.re : WithBot (WithTop ℤ)) ∧ (w.re : WithBot (WithTop ℤ)) < x₁ ∧
    y₀ < (w.im : WithBot (WithTop ℤ)) ∧ (w.im : WithBot (WithTop ℤ)) < y₁}

/-- The dominance region $D(z)$: the union of all axis-parallel open rectangles that contain $z$
and contain no Gaussian prime other than $z$. -/
def dominanceRegion (z : GaussianInt) : Set GaussianInt :=
  {w | ∃ x₀ x₁ y₀ y₁ : WithBot (WithTop ℤ),
    w ∈ openRectangle x₀ x₁ y₀ y₁ ∧ z ∈ openRectangle x₀ x₁ y₀ y₁ ∧
      ∀ p ∈ openRectangle x₀ x₁ y₀ y₁, Prime p → p = z}

/-- Reflection of $w$ in the vertical line through $z$. -/
def reflectVertical (z w : GaussianInt) : GaussianInt := ⟨2 * z.re - w.re, w.im⟩

/-- Reflection of $w$ in the horizontal line through $z$. -/
def reflectHorizontal (z w : GaussianInt) : GaussianInt := ⟨w.re, 2 * z.im - w.im⟩

/-- Is there a Gaussian prime $z = a + bi$, with $a \neq 0$ and $b \neq 0$, such that $D(z)$ is
symmetric about both the vertical line and the horizontal line through $z$? -/
@[category research open, question, AMS 11 52]
theorem mathoverflow_126066 :
    ∃ z : GaussianInt, Prime z ∧ z.re ≠ 0 ∧ z.im ≠ 0 ∧
      (∀ w, reflectVertical z w ∈ dominanceRegion z ↔ w ∈ dominanceRegion z) ∧
      ∀ w, reflectHorizontal z w ∈ dominanceRegion z ↔ w ∈ dominanceRegion z := by
  sorry

end Mathoverflow126066
