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
# Mathoverflow 230288: The Flajolet-Martin constant

In their probabilistic counting algorithm, Flajolet and Martin define a constant
$\varphi = 2^{-1/2} e^\gamma \alpha^{-1}$, where
$$\alpha = \prod_{n \geq 1} \left(\frac{2n}{2n+1}\right)^{(-1)^{t(n)}}$$
and $t(n)$ is the Thue-Morse sequence, the parity of the number of $1$s in the binary expansion
of $n$. The question asks whether $\alpha$ is irrational, and whether it is transcendental.

The related product $\prod_{n \geq 0} ((2n+1)/(2n+2))^{(-1)^{t(n)}}$ equals $2^{-1/2}$, by a
result of Woods and Robbins.

*References:*
- [mathoverflow/230288](https://mathoverflow.net/questions/230288)
-/

@[expose] public section

namespace Mathoverflow230288

/-- The Thue-Morse sequence $t(n)$: the parity of the number of $1$s in the binary expansion
of $n$. -/
def thueMorse (n : ℕ) : ℕ :=
  (Nat.digits 2 n).sum % 2

/-- The Flajolet-Martin constant
$\alpha = \prod_{n \geq 1} ((2n)/(2n+1))^{(-1)^{t(n)}}$, defined as the limit of the
sequential partial products. -/
noncomputable def alpha : ℝ :=
  Filter.limUnder Filter.atTop fun N : ℕ =>
    ∏ n ∈ Finset.Icc 1 N, ((2 * (n : ℝ)) / (2 * (n : ℝ) + 1)) ^ ((-1 : ℤ) ^ thueMorse n)

/-- Is the Flajolet-Martin constant $\alpha$ irrational? -/
@[category research open, question, AMS 11]
theorem mathoverflow_230288 : Irrational alpha := by
  sorry

/-- Is the Flajolet-Martin constant $\alpha$ transcendental? -/
@[category research open, question, AMS 11]
theorem mathoverflow_230288.variants.transcendental : Transcendental ℚ alpha := by
  sorry

end Mathoverflow230288
