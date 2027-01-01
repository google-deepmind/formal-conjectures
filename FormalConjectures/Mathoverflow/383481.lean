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
# Mathoverflow 383481: Primes modulo which the multiplicative order of two is small

This file asks whether, for some fixed $\varepsilon \in (0,1)$, the primes $p$ for which the
multiplicative order of $2$ modulo $p$ is $O(p^\varepsilon)$ have positive density among all
primes.

*References:*
- [mathoverflow/383481](https://mathoverflow.net/questions/383481).
- Asked by [*KhashF*](https://mathoverflow.net/users/128556/khashf).
-/

@[expose] public section

namespace Mathoverflow383481

/-- Are there $\varepsilon \in (0,1)$ and $C > 0$ such that the odd primes $p$ with
$\operatorname{ord}_p(2) \le C p^\varepsilon$ have positive density in the set of primes? -/
@[category research open, question, AMS 11]
theorem mathoverflow_383481 :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∃ C : ℝ, 0 < C ∧
      {p : ℕ | p.Prime ∧ p ≠ 2 ∧
        (orderOf (2 : ZMod p) : ℝ) ≤ C * (p : ℝ) ^ ε}.HasPosDensity {p : ℕ | p.Prime} := by
  sorry

end Mathoverflow383481
