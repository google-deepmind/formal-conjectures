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
# Mathoverflow 499750: Sums of the last two digits in a prime base

Max Alekseyev conjectures that for every integer $k > 78$ there exists an odd prime $p$
such that the sum of the last two digits of $k$ in base $p$ is at least $p$.
The last digit is $k \bmod p$ and the preceding digit is $\lfloor k/p \rfloor \bmod p$;
missing leading digits are taken to be zero.
The conjecture would imply that the sequence of orders of Bernoulli polynomials whose derivative
has integer coefficients is complete.

*References:*
- [mathoverflow/499750](https://mathoverflow.net/questions/499750).
- Asked by [*Max Alekseyev*](https://mathoverflow.net/users/7076/max-alekseyev).
- [OEIS A094960](https://oeis.org/A094960).
-/

@[expose] public section

namespace Mathoverflow499750

/-- For every integer $k > 78$, there exists an odd prime $p$ such that the sum of the last
two digits of $k$ in base $p$ is at least $p$. -/
@[category research open, AMS 11]
theorem mathoverflow_499750 :
    ∀ k : ℕ, 78 < k →
      ∃ p : ℕ, p.Prime ∧ Odd p ∧ p ≤ k % p + (k / p) % p := by
  sorry

end Mathoverflow499750
