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
# OEIS A36236

The sequence A36236 represents the smallest integer $k > 0$ such that $2^k \equiv n \pmod k$,
or $0$ if no such $k$ exists. It is conjectured by Ron Graham (1960) that for any $n > 1$,
there are infinitely many solutions to $2^k \equiv n \pmod k$. Consequently, it is conjectured
that for all $n > 1$, there exists at least one such $k$. Note that $n=1$ is impossible
as $2^k \equiv 1 \pmod k$ implies $k=1$ (but $2^1 \equiv 0 \pmod 1$) or forces a contradiction
regarding the smallest prime divisor.

*References:*
- [OEIS A36236](https://oeis.org/A36236)
-/

@[expose] public section

namespace OeisA36236

/-- For any integer $n > 1$, there exists a positive integer $k$ such that $2^k \equiv n \pmod k$. -/
@[category research open, AMS 11]
theorem exists_pow_two_mod : ∀ n : ℕ, 1 < n → ∃ k : ℕ, 0 < k ∧ 2 ^ k % k = n := by
  sorry

end OeisA36236
