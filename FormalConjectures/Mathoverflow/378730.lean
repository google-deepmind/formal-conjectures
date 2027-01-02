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
# Mathoverflow 378730

Let $x, y, z$ be coprime integers, not necessarily pairwise coprime, such that no proper
subset of $\{x, y, z, -(x + y + z)\}$ sums to zero. The quality of the quadruple is
$$q = \frac{\log(\max(|x|, |y|, |z|, |x + y + z|))}{\log(\operatorname{rad}(xyz(x + y + z)))}.$$
Can the quality be at least $3 + C$ for infinitely many such quadruples, for some $C > 0$?

*References:*
- [MathOverflow 378730](https://mathoverflow.net/questions/378730)
-/

@[expose] public section

namespace Mathoverflow378730

/-- The radical of an integer, the product of the distinct prime factors of its absolute value. -/
def rad (n : ℤ) : ℕ :=
  n.natAbs.primeFactors.prod id

/--
The quality of $(x, y, z)$, using the largest absolute value among $x$, $y$, $z$ and $x + y + z$.
-/
noncomputable def quality (x y z : ℤ) : ℝ :=
  let s := x + y + z
  let m := max (max x.natAbs y.natAbs) (max z.natAbs s.natAbs)
  Real.log (m : ℝ) / Real.log (rad (x * y * z * s) : ℝ)

/--
The largest absolute value among $x$, $y$, $z$ and $x + y + z$.
-/
def height (x y z : ℤ) : ℕ :=
  max (max x.natAbs y.natAbs) (max z.natAbs (x + y + z).natAbs)

/--
Is there $C > 0$ such that infinitely many triples of coprime integers, with no proper subset
sum of $\{x, y, z, -(x + y + z)\}$ equal to zero, have quality at least $3 + C$?
-/
@[category research open, question, AMS 11]
theorem mathoverflow_378730 :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, ∃ x y z : ℤ,
      Int.gcd x (Int.gcd y z) = 1 ∧
      x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ x + y + z ≠ 0 ∧
      x + y ≠ 0 ∧ x + z ≠ 0 ∧ y + z ≠ 0 ∧
      M < height x y z ∧
      3 + C ≤ quality x y z := by
  sorry

end Mathoverflow378730
