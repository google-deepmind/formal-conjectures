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
# Mathoverflow 242286: Irrationality of the prime zeta value $P(2)$

The prime zeta function is $P(s) = \sum_p p^{-s}$, where the sum runs over the primes. The
series for $P(2) = \sum_p p^{-2}$ converges, since it is bounded by $\sum_n n^{-2} = \pi^2/6$.
The question asks whether $P(2)$ is irrational.

*References:*
- [mathoverflow/242286](https://mathoverflow.net/questions/242286)
-/

@[expose] public section

namespace Mathoverflow242286

/-- The prime zeta value $P(2) = \sum_{p \text{ prime}} p^{-2}$. -/
noncomputable def primeZetaTwo : ℝ :=
  ∑' p : Nat.Primes, 1 / (p : ℝ) ^ 2

/-- Is $\sum_{p \text{ prime}} p^{-2}$ irrational? -/
@[category research open, question, AMS 11]
theorem mathoverflow_242286 : Irrational primeZetaTwo := by
  sorry

end Mathoverflow242286
