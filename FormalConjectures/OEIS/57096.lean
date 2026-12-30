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
# OEIS A057096

Saint-Exupéry numbers are ordered products of the three sides of Pythagorean
triangles. It is an open question whether any two distinct Pythagorean triples
can have the same product of their sides. The problem of finding two distinct
Pythagorean triples with the same product was proposed by Eckert (1984). It is
equivalent to finding a nontrivial solution of the Diophantine equation
$x y (x^4 - y^4) = z w (z^4 - w^4)$.

*References:*
- [OEIS A057096](https://oeis.org/A057096)
-/

@[expose] public section

namespace OeisA057096

/-- A helper definition for a Pythagorean triple $(a, b, c)$. -/
def IsPythagoreanTriple (a b c : ℕ) : Prop :=
  a > 0 ∧ b > 0 ∧ c > 0 ∧ a^2 + b^2 = c^2

/--
It is conjectured that for all positive integers $a, b, c, a', b', c'$,
if $(a, b, c)$ and $(a', b', c')$ are Pythagorean triples and their products
are equal, then the triples must be identical (up to permutation, though the
product $abc$ is symmetric). This formalizes the claim that the product of the
sides of a Pythagorean triple is unique to the triple.
-/
@[category research open, AMS 11]
theorem unique_product_pythagorean_triple :
    ∀ a b c a' b' c' : ℕ,
      IsPythagoreanTriple a b c →
      IsPythagoreanTriple a' b' c' →
      a * b * c = a' * b' * c' →
      ({a, b, c} : Multiset ℕ) = {a', b', c'} := by
  sorry

/-- A simple test: verifies the product of the $(3, 4, 5)$ triangle. -/
@[category test, AMS 11]
theorem test_triple_3_4_5 :
    ∃ a b c, IsPythagoreanTriple a b c ∧ a * b * c = 60 := by
  use 3, 4, 5
  constructor
  · rw [IsPythagoreanTriple]
    decide
  · norm_num

end OeisA057096
