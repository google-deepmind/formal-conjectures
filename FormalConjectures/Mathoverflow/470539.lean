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
# Mathoverflow 470539

As $N \to \infty$, the proportion of integers $x \in [1, N]$ for which the interval
$[x - \ln x, x + \ln x]$ contains a prime tends to $1 - e^{-2}$.

The original question asks whether the observed lower bound $c > 0.8$ for this proportion persists
as $N \to \infty$. The accepted answer notes that a lower bound by *some* positive constant is
known, and records the conjecture formalized here.
Heuristically, the number of primes in such an interval behaves like a Poisson random variable
with mean $2$, so the probability of finding at least one prime is $1 - e^{-2}$.

*References:*
- [mathoverflow/470539](https://mathoverflow.net/questions/470539), asked by user
  [*Đào Thanh Oai*](https://mathoverflow.net/users/122662/%c4%90%c3%a0o-thanh-oai).
- [Te15] J. Teräväinen, *Almost primes in almost all short intervals*.
  [arXiv:1510.06005](https://arxiv.org/abs/1510.06005).
-/

@[expose] public section

namespace Mathoverflow470539

open Filter Topology

/-- The number of integers $x$ with $1 \leq x \leq N$ such that the closed interval
$[x - \ln x, x + \ln x]$ contains at least one prime. -/
noncomputable def countNearPrimes (N : ℕ) : ℕ :=
  {x : ℕ | 1 ≤ x ∧ x ≤ N ∧ ∃ p : ℕ, p.Prime ∧
    (x : ℝ) - Real.log x ≤ p ∧ (p : ℝ) ≤ (x : ℝ) + Real.log x}.ncard

/-- The proportion of integers $x \in [1, N]$ for which $[x - \ln x, x + \ln x]$ contains a
prime tends to $1 - e^{-2}$ as $N \to \infty$. -/
@[category research open, AMS 11]
theorem mathoverflow_470539 :
    Tendsto (fun N : ℕ ↦ (countNearPrimes N : ℝ) / N) atTop
      (𝓝 (1 - Real.exp (-2))) := by
  sorry

end Mathoverflow470539
