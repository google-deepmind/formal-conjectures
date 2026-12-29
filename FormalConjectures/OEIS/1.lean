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
# Number of groups of order $n$

$\mathrm{gnu}(n)$ is the number of groups of order $n$, up to isomorphism. The definition is
`GroupNumberFunction.groupNumber`.

*References:*
- [A000001](https://oeis.org/A000001)
- Conway, J. H., Dietrich, H., & O'Brien, E. A. (2008). Counting groups: Gnus, moas, and other
  exotica. The Mathematical Intelligencer, 30(2), 6–15.
  [doi:10.1007/BF02985731](https://doi.org/10.1007/BF02985731)
  ([pdf](https://www.math.auckland.ac.nz/~obrien/research/gnu.pdf))
-/

@[expose] public section

namespace OeisA1

open GroupNumberFunction

/-- There are no groups of order $0$. -/
@[category test, AMS 20]
theorem groupNumber_0 : groupNumber 0 = 0 := groupNumber_zero

/-- There is exactly one group of order $1$, the trivial group. -/
@[category test, AMS 20]
theorem groupNumber_1 : groupNumber 1 = 1 := groupNumber_one

/-- There is exactly one group of order $2$. -/
@[category test, AMS 20]
theorem groupNumber_2 : groupNumber 2 = 1 := groupNumber_of_prime Nat.prime_two

/-- There is exactly one group of order $3$. -/
@[category test, AMS 20]
theorem groupNumber_3 : groupNumber 3 = 1 := groupNumber_of_prime Nat.prime_three

/-- There are exactly two groups of order $4$: the cyclic group and the Klein four-group. -/
@[category test, AMS 20]
theorem groupNumber_4 : groupNumber 4 = 2 := groupNumber_four

/--
"Every positive integer is a group number." This is Conjecture 8.1 of Conway, Dietrich and
O'Brien.

The paper does not consider $\mathrm{gnu}(0)$. Here $\mathrm{gnu}(0) = 0$, as in the OEIS, so the
conjecture says that $\mathrm{gnu}$ is surjective onto the natural numbers.
-/
@[category research open, AMS 20]
theorem groupNumber_surjective : Function.Surjective groupNumber := by
  sorry

/--
A stronger conjecture of R. Keith Dennis: every positive integer is the number of groups of order
$n$ for some squarefree $n$.

The value $0$ is excluded because it is taken only at $n = 0$, which is not squarefree.
-/
@[category research open, AMS 20]
theorem groupNumber_exists_squarefree :
    ∀ y, 0 < y → ∃ x : ℕ, Squarefree x ∧ groupNumber x = y := by
  sorry

/--
Dennis' squarefree conjecture (`groupNumber_exists_squarefree`) implies surjectivity of
`groupNumber`.
-/
@[category API, AMS 20]
theorem groupNumber_surjective_of_exists_squarefree
    (h : ∀ y, 0 < y → ∃ x : ℕ, Squarefree x ∧ groupNumber x = y) :
    Function.Surjective groupNumber := by
  intro y
  obtain rfl | hy := Nat.eq_zero_or_pos y
  · exact ⟨0, groupNumber_zero⟩
  · obtain ⟨x, -, hx⟩ := h y hy
    exact ⟨x, hx⟩

end OeisA1
