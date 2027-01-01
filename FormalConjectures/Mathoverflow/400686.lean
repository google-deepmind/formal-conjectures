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
# Mathoverflow 400686

For an odd prime $p$, let $\operatorname{ord}_p(2)$ be the multiplicative order of $2$ modulo
$p$. Does the series $\sum_p 1 / \operatorname{ord}_p(2)^2$ over the odd primes converge?
This is a weakened form of the expectation behind Artin's conjecture that these orders are
often large.

*References:*
- [mathoverflow/400686](https://mathoverflow.net/questions/400686), asked by user
  [*Daniel Loughran*](https://mathoverflow.net/users/5101/daniel-loughran).
-/

@[expose] public section

namespace Mathoverflow400686

/-- Does $\sum_p 1 / \operatorname{ord}_p(2)^2$, summed over the odd primes $p$, converge? -/
@[category research open, question, AMS 11]
theorem mathoverflow_400686 :
    Summable (fun p : {p : ℕ // p.Prime ∧ p ≠ 2} =>
      1 / (orderOf (2 : ZMod p.1) : ℝ) ^ 2) := by
  sorry

end Mathoverflow400686
