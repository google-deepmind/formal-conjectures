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
# Tao's Optimization Constant 31a / Chvátal--Sankoff constant for a binary alphabet

`C31a` is the limit of `E[λ_{n,2}] / n`, where `λ_{n,2}` is the length of the longest common
subsequence of two uniformly random binary strings of length `n`.

The limit is well defined [CS1975]; its value is unknown, with known range
`0.792665992 ≤ C31a ≤ 0.826280`.

*References:*
- [Tao's Optimization Constant 31a](https://teorth.github.io/optimizationproblems/constants/31a.html)
- [CS1975] Chvátal, V., Sankoff, D., *Longest common subsequences of two random sequences*,
  J. Appl. Probab. 12 (1975), 306--315.
- [L2009] Lueker, G. S., *Improved bounds on the average length of longest common
  subsequences*, J. ACM 56 (2009), 1--38.
- [H2024] Heineman, G. T. et al., *Improved lower bounds on the expected length of longest
  common subsequences*, arXiv:2407.10925 (2024).
-/

@[expose] public section

open Filter

namespace Constant31a

/-- The length of a longest common subsequence of two words: the largest `m` for which both
words admit a strictly increasing selection of `m` equal letters. -/
noncomputable def lcsLength {n k : ℕ} (x y : Fin n → Fin k) : ℕ :=
  sSup {m : ℕ | ∃ i j : Fin m → Fin n, StrictMono i ∧ StrictMono j ∧ ∀ t, x (i t) = y (j t)}

/-- The expected longest common subsequence length of two uniformly random words of length
`n` over an alphabet of size `k`. -/
noncomputable def meanLCS (n k : ℕ) : ℝ :=
  (∑ x : Fin n → Fin k, ∑ y : Fin n → Fin k, (lcsLength x y : ℝ)) /
    ((Fintype.card (Fin n → Fin k) : ℝ) ^ 2)

/-- **Tao's Optimization Constant 31a / binary Chvátal--Sankoff constant**: the limit of
`E[λ_{n,2}] / n`. -/
@[optimization_constant "31a"]
noncomputable def C31a : ℝ :=
  limUnder atTop (fun n : ℕ => meanLCS n 2 / (n : ℝ))

/-- The lower bound `0.792665992` of Heineman et al. [H2024]. -/
@[category research solved, AMS 60 68]
theorem c31a_lower_bound : (0.792665992 : ℝ) ≤ C31a := by
  sorry

/-- The upper bound `0.826280` of Lueker [L2009]. -/
@[category research solved, AMS 60 68]
theorem c31a_upper_bound : C31a ≤ 0.826280 := by
  sorry

def c31a_eq.answer : ℝ := sorry

/-- What is the binary Chvátal--Sankoff constant? The known range is
`0.792665992 ≤ C31a ≤ 0.826280`. -/
@[category research open, question value, AMS 60 68]
theorem c31a_eq : C31a = c31a_eq.answer := by
  sorry

end Constant31a
