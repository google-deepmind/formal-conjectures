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
# Growth exponents of infinite Sidon sets of primes

*References:*
- [tianyi_ye, MathOverflow 518055](https://mathoverflow.net/questions/518055)
-/

@[expose] public section

namespace Mathoverflow518055

open Filter

/--
For each $c<1/2$, can an infinite Sidon set of primes be chosen with lower
counting exponent at least $c$? Integer cutoffs suffice since the count is
constant between successive integers and $\log(n+1)/\log n$ tends to one.
-/
@[category research open, question, AMS 11]
theorem prime_sidon_exponent :
    ∀ c : ℝ, c < 1 / 2 → ∃ A : Set ℕ, A.Infinite ∧ A ⊆ {p | Nat.Prime p} ∧ IsSidon A ∧
      c ≤ liminf (fun n : ℕ ↦ Real.log ((A ∩ Set.Icc 1 n).ncard : ℝ) /
        Real.log (n : ℝ)) atTop := by
  sorry

end Mathoverflow518055
