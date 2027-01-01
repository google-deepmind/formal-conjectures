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
# MathOverflow 303500: Latin transversals in Latin cubes

In 1967 Ryser conjectured that every Latin square of odd order has a Latin transversal. Zhi-Wei Sun
asked the analogous question for Latin cubes: does every $n \times n \times n$ Latin cube contain a
Latin transversal?

Sun proved that every subcube of the Cayley addition table of $\mathbb{Z}/N\mathbb{Z}$ contains a
Latin transversal, and conjectured in 2008 that the answer is positive for every Latin cube.

A Latin cube of order $n$ is an $n \times n \times n$ array with symbols in a set of size $n$ such
that every line, obtained by varying one coordinate, contains each symbol exactly once. A Latin
transversal is a set of $n$ entries such that, for each of the three coordinates, the entries have
distinct values of that coordinate, and the entries contain distinct symbols.

*References:*
- [MathOverflow 303500](https://mathoverflow.net/questions/303500), asked by
  [*Zhi-Wei Sun*](https://mathoverflow.net/users/124654/zhi-wei-sun).
- [Su08] Z.-W. Sun, *An additive theorem and restricted sumsets*, Math. Res. Lett. 15 (2008),
  1263–1276, [arXiv:math/0610981](https://arxiv.org/abs/math/0610981), Conjecture 1.1.
-/

@[expose] public section

namespace Mathoverflow303500

/--
A Latin cube of order $n$: an array with symbols in $\operatorname{Fin} n$ such that each line,
obtained by varying one of the three coordinates, contains every symbol exactly once.
-/
structure LatinCube (n : ℕ) where
  /-- The symbol in position $(i, j, k)$. -/
  entry : Fin n → Fin n → Fin n → Fin n
  /-- Each line in the first direction contains every symbol exactly once. -/
  line₁ : ∀ j k, Function.Bijective fun i ↦ entry i j k
  /-- Each line in the second direction contains every symbol exactly once. -/
  line₂ : ∀ i k, Function.Bijective fun j ↦ entry i j k
  /-- Each line in the third direction contains every symbol exactly once. -/
  line₃ : ∀ i j, Function.Bijective fun k ↦ entry i j k

/--
A Latin transversal of a Latin cube, given by two permutations $\sigma$ and $\tau$: the $n$ entries
in positions $(i, \sigma(i), \tau(i))$ contain distinct symbols.
-/
def HasLatinTransversal {n : ℕ} (L : LatinCube n) : Prop :=
  ∃ σ τ : Equiv.Perm (Fin n), Function.Injective fun i ↦ L.entry i (σ i) (τ i)

/-- The cyclic Latin cube $(i, j, k) \mapsto i + j + k$ of order $n$. -/
def cyclicCube (n : ℕ) : LatinCube n where
  entry i j k := i + j + k
  line₁ j k := Finite.injective_iff_bijective.mp fun a b h ↦ by
    have h' : a + (j + k) = b + (j + k) := by simpa [add_assoc] using h
    exact add_right_cancel h'
  line₂ i k := Finite.injective_iff_bijective.mp fun a b h ↦ by
    have h' : a + (i + k) = b + (i + k) := by
      have h'' : i + a + k = i + b + k := h
      simpa [add_assoc, add_left_comm, add_comm] using h''
    exact add_right_cancel h'
  line₃ i j := Finite.injective_iff_bijective.mp fun a b h ↦ by
    have h' : a + (i + j) = b + (i + j) := by
      have h'' : i + j + a = i + j + b := h
      simpa [add_comm] using h''
    exact add_right_cancel h'

/-- The cyclic Latin cube of order $1$ has a Latin transversal. -/
@[category test, AMS 5]
theorem cyclicCube_one_transversal : HasLatinTransversal (cyclicCube 1) := by
  exact ⟨1, 1, fun a b _ ↦ Subsingleton.elim a b⟩

/--
Does every $n \times n \times n$ Latin cube contain a Latin transversal?
-/
@[category research open, question, AMS 5]
theorem mathoverflow_303500 : ∀ n : ℕ, 0 < n → ∀ L : LatinCube n, HasLatinTransversal L := by
  sorry

end Mathoverflow303500
