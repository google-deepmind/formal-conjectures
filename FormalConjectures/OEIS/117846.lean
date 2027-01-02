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
# OEIS A117846

Let $b_n(k)$ be a sequence defined by $b_n(1) = 2n - 1$ and $b_n(k+1) = b_n(k) + (b_n(k) \pmod k)$.
It is conjectured that for every $n \geq 1$, the sequence $b_n(k)$ eventually becomes an
arithmetic progression, i.e., $b_n(k+1) - b_n(k)$ is constant for sufficiently large $k$.

*References:*
- [OEIS A117846](https://oeis.org/A117846)
-/

@[expose] public section

namespace OeisA117846

/-- The sequence $b_n(k)$ defined by $b_n(1) = 2n-1$ and $b_n(k+1) = b_n(k) + (b_n(k) \pmod k)$. -/
def b (n : ℕ) : ℕ → ℕ
  | 0 => 2 * n - 1
  | k + 1 => let prev := b n k
             prev + (prev % (k + 1))

/-- The sequence $b_n(k)$ is eventually an arithmetic progression for all $n \geq 1$. -/
@[category research open, AMS 11]
theorem eventually_arithmetic (n : ℕ) (hn : 0 < n) :
    ∃ (d K : ℕ), 0 < K ∧ ∀ (k : ℕ), K ≤ k → b n (k + 1) = b n k + d := by
  sorry

end OeisA117846
