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
# Tao's Optimization Constant 91a / average edit distance between random binary strings

`C91a` is the limit of `e_n / n`, where `e_n` is the expected edit distance between two
independent uniformly random binary strings of length `n`. The limit exists by subadditivity.

The known range is `0.216276 ≤ C91a ≤ 0.315514`.

*References:*
- [Tao's Optimization Constant 91a](https://teorth.github.io/optimizationproblems/constants/91a.html)
- [J2026] Jack, L., *Lower bounds on the average edit distance between two random strings*,
  2026.
- [R2024] Rosenfeld, M., *Upper bounds on the average edit distance between two random
  strings*, arXiv:2407.18113 (2024).
- [BS2026] Bilardi, G., Schimd, M., *Computable bounds and Monte Carlo estimates of the
  expected edit distance*, Information 17 (2026), 685; arXiv:2211.07644.
-/

@[expose] public section

open Filter

namespace Constant91a

/-- The edit distance between two words: the least number of single-letter insertions,
deletions and substitutions turning one word into the other. -/
def ed {α : Type*} [DecidableEq α] : List α → List α → ℕ
  | [], ys => ys.length
  | xs, [] => xs.length
  | x :: xs, y :: ys =>
      min (ed xs ys + if x = y then 0 else 1)
        (min (ed xs (y :: ys) + 1) (ed (x :: xs) ys + 1))
termination_by xs ys => xs.length + ys.length
decreasing_by
  all_goals simp_wf
  omega

/-- The expected edit distance between two independent uniformly random binary strings of
length `n`. -/
noncomputable def expectedEdit (n : ℕ) : ℝ :=
  (∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
    (ed (List.ofFn x) (List.ofFn y) : ℝ)) / ((Fintype.card (Fin n → Bool) : ℝ) ^ 2)

/-- **Tao's Optimization Constant 91a / average edit distance constant**: the limit of
`e_n / n`. -/
@[optimization_constant "91a"]
noncomputable def C91 : ℝ :=
  limUnder atTop (fun n : ℕ => expectedEdit n / (n : ℝ))

/-- The lower bound `0.216276` of Jack [J2026]. -/
@[category research solved, AMS 68]
theorem c91_lower_bound : (0.216276 : ℝ) ≤ C91 := by
  sorry

/-- The upper bound `0.315514` of Rosenfeld [R2024]. -/
@[category research solved, AMS 68]
theorem c91_upper_bound : C91 ≤ 0.315514 := by
  sorry

def c91_eq.answer : ℝ := sorry

/-- What is the average edit distance constant for binary strings? The known range is
`0.216276 ≤ C91a ≤ 0.315514`. -/
@[category research open, question value, AMS 68]
theorem c91_eq : C91 = c91_eq.answer := by
  sorry

end Constant91a
