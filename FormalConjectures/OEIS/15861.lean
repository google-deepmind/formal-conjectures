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
# Infinitely many integers with $\sigma(k) = \sigma(k + 3)$

Let $\sigma(k)$ denote the sum of the positive divisors of $k$. OEIS A015861 lists the positive
integers $k$ for which $\sigma(k) = \sigma(k + 3)$, beginning with $382, 8922, 11935, \dots$.
It is an open problem whether there are infinitely many such integers.

*References:*
- [A015861](https://oeis.org/A015861)
- P. Erdős, C. Pomerance, and A. Sárközy, *On locally repeated values of certain arithmetic
  functions, II*, Acta Mathematica Hungarica, Vol. 49, 1987, pp. 251–259.
-/

@[expose] public section

namespace OeisA15861

/-- The sum of the positive divisors of $k$, denoted $\sigma(k)$. -/
def sigma (k : ℕ) : ℕ := (Nat.divisors k).sum id

@[category test, AMS 11]
theorem sigma_382_eq_sigma_385 : sigma 382 = sigma 385 := by
  decide

@[category test, AMS 11]
theorem sigma_1_ne_sigma_4 : sigma 1 ≠ sigma 4 := by
  decide

/--
Conjecture: There are infinitely many positive integers $k$ such that
$\sigma(k) = \sigma(k + 3)$, where $\sigma(k) = \sum_{d \mid k} d$ is the sum of the positive
divisors of $k$.
-/
@[category research open, AMS 11]
theorem conjecture : Set.Infinite {k : ℕ | 0 < k ∧ sigma k = sigma (k + 3)} := by
  sorry

end OeisA15861
