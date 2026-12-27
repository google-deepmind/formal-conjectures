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
# Mathoverflow 173442: Transcendence of the base-changed decimal expansion of $\sqrt{2}$

Let $d_1, d_2, d_3, \ldots$ be the decimal digits of $\sqrt{2} = 1.41421\ldots$ after the decimal
point. For an integer $b > 10$, let $\theta_b = \sum_{k \geq 1} d_k b^{-k}$ be the number whose
base-$b$ expansion has the same digits. This file asks whether $\theta_b$ is transcendental.

Since the digit string of $\sqrt{2}$ is not eventually periodic, $\theta_b$ is irrational, and it
uses only the digits $0, \ldots, 9$, so it is not normal in base $b$.

*References:*
- [mathoverflow/173442](https://mathoverflow.net/questions/173442).
- [mathoverflow/173414](https://mathoverflow.net/questions/173414).
-/

@[expose] public section

namespace Mathoverflow173442

/-- The $k$-th digit after the decimal point in the decimal expansion of $\sqrt{2}$. -/
noncomputable def sqrtTwoDigit (k : ℕ) : ℕ :=
  ⌊Real.sqrt 2 * 10 ^ k⌋₊ % 10

/-- The number $\theta_b$ obtained by reading the decimal digits of $\sqrt{2}$ in base $b$. -/
noncomputable def theta (b : ℕ) : ℝ :=
  ∑' k : ℕ, (sqrtTwoDigit (k + 1) : ℝ) / (b : ℝ) ^ (k + 1)

/-- For every integer $b > 10$, is $\theta_b$ transcendental? -/
@[category research open, question, AMS 11]
theorem mathoverflow_173442 :
    ∀ b : ℕ, 10 < b → Transcendental ℚ (theta b) := by
  sorry

end Mathoverflow173442
