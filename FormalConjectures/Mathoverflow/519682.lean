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
# Mathoverflow 519682: Transcendence of a series with double-exponential denominators

Let $b$ be a nonzero algebraic number. Consider the complex series
$$\sum_{n\ge0}\frac{b^n}{\prod_{j=0}^{n-1}(2^{2^n}-2^{2^j})},$$
where the product for $n=0$ is empty and equals $1$. The series is expected to be
transcendental.

*References:*
- [mathoverflow/519682](https://mathoverflow.net/questions/519682).
- Asked by [*joaopa*](https://mathoverflow.net/users/33128/joaopa).
-/

@[expose] public section

namespace Mathoverflow519682

/-- The $n$-th term of the series, for a complex parameter $b$. -/
noncomputable def term (b : ℂ) (n : ℕ) : ℂ :=
  b ^ n / ∏ j ∈ Finset.range n, ((2 : ℂ) ^ (2 ^ n) - (2 : ℂ) ^ (2 ^ j))

/-- For every nonzero algebraic number $b\in\mathbb C$, the sum
$\sum_{n\ge0} b^n/\prod_{j=0}^{n-1}(2^{2^n}-2^{2^j})$ is transcendental over $\mathbb Q$. -/
@[category research open, AMS 11]
theorem mathoverflow_519682 :
    ∀ b : ℂ, IsAlgebraic ℚ b → b ≠ 0 → Transcendental ℚ (∑' n : ℕ, term b n) := by
  sorry

end Mathoverflow519682
