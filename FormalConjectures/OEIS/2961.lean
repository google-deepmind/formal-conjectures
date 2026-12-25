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
# Infinitely many consecutive integers with equal sum of divisors

Let $\sigma(n)$ denote the sum of the positive divisors of $n$. OEIS A002961 lists the positive
integers $n$ for which $\sigma(n) = \sigma(n + 1)$. It is an open problem whether this sequence
is infinite.

*References:*
- [A002961](https://oeis.org/A002961)
- P. Erdős, C. Pomerance, and A. Sárközy, "On locally repeated values of certain arithmetic
  functions, II", *Acta Mathematica Hungarica* **49** (1987), 251–259.
- R. K. Guy, *Unsolved Problems in Number Theory*, 3rd ed., Springer, 2004, Section B13.
-/

@[expose] public section

namespace OeisA2961

/-- The sum of the positive divisors of $n$, denoted $\sigma(n)$. -/
def sigma (n : ℕ) : ℕ := (Nat.divisors n).sum id

@[category test, AMS 11]
theorem sigma_14_eq_sigma_15 : sigma 14 = sigma 15 := by
  decide

@[category test, AMS 11]
theorem sigma_206_eq_sigma_207 : sigma 206 = sigma 207 := by
  decide

@[category test, AMS 11]
theorem sigma_1_ne_sigma_2 : sigma 1 ≠ sigma 2 := by
  decide

/--
There are infinitely many positive integers $n$ such that
$\sigma(n) = \sigma(n + 1)$, where $\sigma(n) = \sum_{d \mid n} d$ is the sum of the positive
divisors of $n$.

OEIS A002961 notes: "Whether this sequence is infinite is an unsolved problem, as noted in many
of the references and links."
-/
@[category research open, AMS 11]
theorem infinitely_many_equal_sigma :
    Set.Infinite {n : ℕ | 0 < n ∧ sigma n = sigma (n + 1)} := by
  sorry

end OeisA2961
