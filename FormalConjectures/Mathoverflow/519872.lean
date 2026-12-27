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
# Mathoverflow 519872: Irrationality of $\sum_{n \geq 1} \zeta(2n) / n^2$

Is $S = \sum_{n \geq 1} \zeta(2n) / n^2$ irrational? The question records the equivalent form
$S = \pi^2 / 3 - \sum_{k \geq 1} \log^2(1 + 1/k)$, obtained from the dilogarithm identity
$S = \sum_{k \geq 1} \operatorname{Li}_2(k^{-2})$ and Landen's identity.

*References:*
- [mathoverflow/519872](https://mathoverflow.net/questions/519872).
-/

@[expose] public section

namespace Mathoverflow519872

/-- Is $\sum_{n \geq 1} \zeta(2n) / n^2$ irrational? -/
@[category research open, question, AMS 11]
theorem mathoverflow_519872 :
    Irrational (∑' n : ℕ, (riemannZeta (2 * (n + 1))).re / (n + 1) ^ 2) := by
  sorry

/-- The equivalent form: is $\pi^2 / 3 - \sum_{k \geq 1} \log^2(1 + 1/k)$ irrational? -/
@[category research open, question, AMS 11]
theorem mathoverflow_519872.variants.log_form :
    Irrational (Real.pi ^ 2 / 3 - ∑' k : ℕ, Real.log (1 + 1 / (k + 1)) ^ 2) := by
  sorry

end Mathoverflow519872
