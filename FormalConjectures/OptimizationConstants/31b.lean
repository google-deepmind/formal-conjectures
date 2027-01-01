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
# Tao's Optimization Constant 31b / Chvátal--Sankoff constant for a four-letter alphabet

`C31b` is the limit of `E[λ_{n,4}] / n`, where `λ_{n,4}` is the length of the longest common
subsequence of two uniformly random strings of length `n` over a four-letter alphabet.

The limit is well defined; its value is unknown, with known range
`0.614333 ≤ C31b ≤ 0.708236`.

*References:*
- [Tao's Optimization Constant 31b](https://teorth.github.io/optimizationproblems/constants/31b.html)
- [CS1975] Chvátal, V., Sankoff, D., *Longest common subsequences of two random sequences*,
  J. Appl. Probab. 12 (1975), 306--315.
- [D1994] Dančík, V., *Expected length of longest common subsequences*, PhD thesis,
  University of Warwick, 1994.
- [H2024] Heineman, G. T. et al., *Improved lower bounds on the expected length of longest
  common subsequences*, arXiv:2407.10925 (2024).
-/

@[expose] public section

open Filter

namespace Constant31b

/-- The length of a longest common subsequence of two words: the largest `m` for which both
words admit a strictly increasing selection of `m` equal letters. -/
noncomputable def lcsLength {n k : ℕ} (x y : Fin n → Fin k) : ℕ :=
  sSup {m : ℕ | ∃ i j : Fin m → Fin n, StrictMono i ∧ StrictMono j ∧ ∀ t, x (i t) = y (j t)}

/-- The expected longest common subsequence length of two uniformly random words of length
`n` over an alphabet of size `k`. -/
noncomputable def meanLCS (n k : ℕ) : ℝ :=
  (∑ x : Fin n → Fin k, ∑ y : Fin n → Fin k, (lcsLength x y : ℝ)) /
    ((Fintype.card (Fin n → Fin k) : ℝ) ^ 2)

/-- **Tao's Optimization Constant 31b / Chvátal--Sankoff constant for four letters**: the
limit of `E[λ_{n,4}] / n`. -/
@[optimization_constant "31b"]
noncomputable def C31b : ℝ :=
  limUnder atTop (fun n : ℕ => meanLCS n 4 / (n : ℝ))

/-- The lower bound `0.614333` of Heineman et al. [H2024]. -/
@[category research solved, AMS 60 68]
theorem c31b_lower_bound : (0.614333 : ℝ) ≤ C31b := by
  sorry

/-- The upper bound `0.708236` of Dančík [D1994]. -/
@[category research solved, AMS 60 68]
theorem c31b_upper_bound : C31b ≤ 0.708236 := by
  sorry

def c31b_eq.answer : ℝ := sorry

/-- What is the four-letter Chvátal--Sankoff constant? The known range is
`0.614333 ≤ C31b ≤ 0.708236`. -/
@[category research open, question value, AMS 60 68]
theorem c31b_eq : C31b = c31b_eq.answer := by
  sorry

end Constant31b
