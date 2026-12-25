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

public import Mathlib.Order.Monotone.Basic

@[expose] public section

namespace Nat

/--
The Tribonacci sequence (OEIS A000073): $T(0) = T(1) = 0$, $T(2) = 1$ and
$T(n+3) = T(n+2) + T(n+1) + T(n)$.
-/
def tribonacci : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | n + 3 => tribonacci (n + 2) + tribonacci (n + 1) + tribonacci n

/-- The Tribonacci sequence is nondecreasing at each step. -/
theorem tribonacci_le_tribonacci_succ (n : ℕ) : tribonacci n ≤ tribonacci (n + 1) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | m + 3 =>
      have h1 : tribonacci (m + 2) ≤ tribonacci (m + 3) := ih (m + 2) (by omega)
      have h2 : tribonacci (m + 1) ≤ tribonacci (m + 2) := ih (m + 1) (by omega)
      have h3 : tribonacci m ≤ tribonacci (m + 1) := ih m (by omega)
      show tribonacci (m + 3) ≤ tribonacci (m + 4)
      have e1 : tribonacci (m + 3) = tribonacci (m + 2) + tribonacci (m + 1) + tribonacci m := rfl
      have e2 : tribonacci (m + 4) =
        tribonacci (m + 3) + tribonacci (m + 2) + tribonacci (m + 1) := rfl
      omega

/-- The Tribonacci sequence is monotone. -/
theorem tribonacci_mono : Monotone tribonacci :=
  monotone_nat_of_le_succ tribonacci_le_tribonacci_succ

/-- The Tribonacci sequence grows at least linearly: $n \le T(n)$ for $n \ge 6$. -/
theorem le_tribonacci {n : ℕ} (hn : 6 ≤ n) : n ≤ tribonacci n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, hn with
    | 6, _ => decide
    | 7, _ => decide
    | 8, _ => decide
    | m + 9, _ =>
      have h1 := ih (m + 8) (by omega) (by omega)
      have h2 := ih (m + 7) (by omega) (by omega)
      have h3 := ih (m + 6) (by omega) (by omega)
      have e : tribonacci (m + 9) =
        tribonacci (m + 8) + tribonacci (m + 7) + tribonacci (m + 6) := rfl
      omega

end Nat
