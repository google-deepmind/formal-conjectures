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
# Mathoverflow 511367

Does Goldbach's conjecture hold for powers of two? That is, is every power of two $2^k$ with
$k > 2$ the sum of two primes?

*References:*
- [mathoverflow/511367](https://mathoverflow.net/questions/511367)
-/

@[expose] public section

namespace Mathoverflow511367

/-- Every power of two $2^k$ with $k > 2$ is the sum of two primes. -/
@[category research open, question, AMS 11]
theorem mathoverflow_511367 :
    ∀ k : ℕ, 2 < k → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 ^ k := by
  sorry

/-- $2^3 = 3 + 5$. -/
@[category test, AMS 11]
theorem example_three : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 ^ 3 :=
  ⟨3, 5, by norm_num, by norm_num, by norm_num⟩

/-- $2^4 = 5 + 11$. -/
@[category test, AMS 11]
theorem example_four : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 ^ 4 :=
  ⟨5, 11, by norm_num, by norm_num, by norm_num⟩

end Mathoverflow511367
