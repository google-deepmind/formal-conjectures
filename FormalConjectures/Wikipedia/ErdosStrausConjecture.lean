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
# Erdős–Straus Conjecture

For every integer $n \ge 2$, there exist positive integers $x, y, z$ such that
$\frac{4}{n} = \frac{1}{x} + \frac{1}{y} + \frac{1}{z}$.

*References:*
- [Wikipedia](https://en.wikipedia.org/wiki/Erd%C5%91s%E2%80%93Straus_conjecture)
- Erdős, P. (1950). *Az 1/x1 + 1/x2 + ... + 1/xn = a/b egyenlet egész számú
  megoldásairól*. Mat. Lapok (in Hungarian). 1: 192–210.
-/

@[expose] public section

namespace ErdosStrausConjecture

/-- `n` admits a positive-integer solution to the Erdős–Straus equation. -/
def HasErdosStrausSolution (n : ℕ) : Prop :=
  ∃ x y z : ℕ,
    0 < x ∧ 0 < y ∧ 0 < z ∧
      (4 : ℚ) / (n : ℚ) =
        (1 : ℚ) / (x : ℚ) + (1 : ℚ) / (y : ℚ) + (1 : ℚ) / (z : ℚ)

@[category test, AMS 11]
theorem hasErdosStrausSolution_two : HasErdosStrausSolution 2 := by
  refine ⟨1, 2, 2, by norm_num, by norm_num, by norm_num, ?_⟩
  norm_num

@[category test, AMS 11]
theorem hasErdosStrausSolution_five : HasErdosStrausSolution 5 := by
  refine ⟨2, 4, 20, by norm_num, by norm_num, by norm_num, ?_⟩
  norm_num

/--
For every integer $n \ge 2$, there exist positive integers $x, y, z$ such that
$\frac{4}{n} = \frac{1}{x} + \frac{1}{y} + \frac{1}{z}$.
-/
@[category research open, AMS 11]
theorem erdos_straus_conjecture :
    ∀ n : ℕ, 2 ≤ n → HasErdosStrausSolution n := by
  sorry

end ErdosStrausConjecture
