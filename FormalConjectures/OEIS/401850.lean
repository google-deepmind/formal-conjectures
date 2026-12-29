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
# OEIS A401850

$a(n)$ is the number of sets $\{u, v, w\}$ of vectors in $\mathbb{Z}^3$ with $u + v + w = 0$ and
$|u|^2 = |v|^2 = |w|^2 = 2n$.

*References:*
- [OEIS A401850](https://oeis.org/A401850)
-/

@[expose] public section

namespace OeisA401850

/-- A vector in $\mathbb{Z}^3$. -/
abbrev Vec := ℤ × ℤ × ℤ

/-- The squared Euclidean norm of a lattice vector. -/
def normSq (u : Vec) : ℤ := u.1 ^ 2 + u.2.1 ^ 2 + u.2.2 ^ 2

/-- The sets $\{u, v, w\}$ of vectors in $\mathbb{Z}^3$ with $u + v + w = 0$ and
$|u|^2 = |v|^2 = |w|^2 = 2n$. -/
def triangles (n : ℕ) : Set (Finset Vec) :=
  {s | s.card = 3 ∧ ∀ u ∈ s, normSq u = 2 * n ∧ (∑ v ∈ s, v) = 0}

/-- $a(n)$, the number of such sets. -/
noncomputable def a (n : ℕ) : ℕ := (triangles n).ncard

/-- OEIS A401850 conjecture: $a(n) > 0$ if and only if $n = x^2 + xy + y^2$ for some integers
$x, y$. -/
@[category research open, AMS 11 52]
theorem a_pos_iff (n : ℕ) (hn : 1 ≤ n) :
    0 < a n ↔ ∃ x y : ℤ, (n : ℤ) = x ^ 2 + x * y + y ^ 2 := by
  sorry

end OeisA401850
