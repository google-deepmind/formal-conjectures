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
import FormalConjectures.Wikipedia.PollocksConjecture

/-! A family of five-term witnesses with two symmetric pairs. -/
namespace Batch098
open PollocksConjecture

theorem six (n : ℕ) : 6 * tetrahedral n = n * (n + 1) * (n + 2) := by
  unfold tetrahedral
  apply Nat.mul_div_cancel'
  apply Nat.dvd_of_mod_eq_zero
  have aux (r : ℕ) (hr : r < 6) :
      (r * (r + 1) * (r + 2)) % 6 = 0 := by
    interval_cases r <;> decide
  have e := aux (n % 6) (Nat.mod_lt _ (by decide))
  have h : n ≡ n % 6 [MOD 6] := (Nat.mod_mod n 6).symm
  have hh : n * (n + 1) * (n + 2) ≡ n % 6 * (n % 6 + 1) * (n % 6 + 2) [MOD 6] :=
    (h.mul (h.add_right 1)).mul (h.add_right 2)
  exact Eq.trans hh e

theorem pair (a b : ℕ) :
    tetrahedral a + tetrahedral (a + 2 * b) =
      2 * tetrahedral (a + b) + (a + b + 1) * b ^ 2 := by
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 6 by decide)
  rw [mul_add 6, six, six, mul_add 6 (2 * tetrahedral (a + b)), mul_left_comm 6 2, six]
  ring

theorem witness (a b c d t : ℕ) :
    ∃ f : Fin 5 → ℕ,
      2 * tetrahedral (a + b) + (a + b + 1) * b ^ 2 +
      (2 * tetrahedral (c + d) + (c + d + 1) * d ^ 2) + tetrahedral t =
      ∑ i, tetrahedral (f i) := by
  refine ⟨![a, a + 2 * b, c, c + 2 * d, t], ?_⟩
  rw [← pair, ← pair]
  simp [Fin.sum_univ_succ, add_assoc]

#print axioms six
#print axioms pair
#print axioms witness
end Batch098
