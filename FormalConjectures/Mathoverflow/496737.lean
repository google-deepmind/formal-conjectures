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
# MathOverflow 496737

Quartic identity involving alternating sums and squares of alternating quartic sums.

Do there exist infinitely many pairs of integer 4-tuples $(a_1, a_2, a_3, a_4)$ and
$(b_1, b_2, b_3, b_4)$ of non-zero integers such that all 8 numbers are pairwise distinct,
no number is the negative of another, $\gcd(a_1, \dots, b_4) = 1$, and
$$a_1^4 - a_2^4 + a_3^4 - a_4^4 = 6 (b_1^4 - b_2^4 + b_3^4 - b_4^4)^2$$

*References:*
- [MathOverflow 496737](https://mathoverflow.net/questions/496737), asked by user
  [*Tien Dinh*](https://mathoverflow.net/users/549770/tien-dinh).
-/

@[expose] public section

namespace Mathoverflow496737

/-- A pair of 4-tuples $(a, b)$ satisfies the conditions of MathOverflow 496737 if:
1. All 8 elements are non-zero.
2. All 8 elements are pairwise distinct.
3. No element is the negative of another element.
4. The greatest common divisor of all 8 elements is 1.
5. $(a_0)^4 - (a_1)^4 + (a_2)^4 - (a_3)^4 = 6 \cdot ((b_0)^4 - (b_1)^4 + (b_2)^4 - (b_3)^4)^2$. -/
def IsValid (a b : Fin 4 → ℤ) : Prop :=
  let t : Fin 4 ⊕ Fin 4 → ℤ := Sum.elim a b
  (∀ i, t i ≠ 0) ∧
  Function.Injective t ∧
  (∀ i j, t i ≠ - t j) ∧
  ([a 0, a 1, a 2, a 3, b 0, b 1, b 2, b 3].foldr (fun x acc => Nat.gcd x.natAbs acc) 0 = 1) ∧
  (a 0) ^ 4 - (a 1) ^ 4 + (a 2) ^ 4 - (a 3) ^ 4 =
    6 * ((b 0) ^ 4 - (b 1) ^ 4 + (b 2) ^ 4 - (b 3) ^ 4) ^ 2

/-- There exist infinitely many pairs of integer 4-tuples $(a, b)$ satisfying `IsValid a b`. -/
@[category research open, AMS 11]
theorem mathoverflow_496737 :
    Set.Infinite { p : (Fin 4 → ℤ) × (Fin 4 → ℤ) | IsValid p.1 p.2 } := by
  sorry

end Mathoverflow496737
