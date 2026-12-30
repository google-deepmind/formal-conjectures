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
# Mathoverflow 511070: Primes in short intervals determined by the Euler–Mascheroni constant

Let $\gamma$ be the Euler–Mascheroni constant. This file formalizes the mathematical question of
whether, for every real $x\ge 2$, there is a prime $p$ with
$x-2e^{-\gamma}(\ln x)^2<p\le x$.
The source also asks whether this statement is plausible under probabilistic models of the primes;
that heuristic question is not formalized here.

*References:*
- [mathoverflow/511070](https://mathoverflow.net/questions/511070).
- Asked by [*Bogdan Grechuk*](https://mathoverflow.net/users/89064/bogdan-grechuk).
-/

@[expose] public section

namespace Mathoverflow511070

/-- For every real $x\ge 2$, is there a prime $p$ satisfying
$x-2e^{-\gamma}(\ln x)^2<p\le x$, where $\gamma$ is the Euler–Mascheroni constant? -/
@[category research open, question, AMS 11]
theorem mathoverflow_511070 :
    ∀ x : ℝ, 2 ≤ x → ∃ p : ℕ, p.Prime ∧
      x - 2 * Real.exp (-Real.eulerMascheroniConstant) * (Real.log x) ^ 2 < (p : ℝ) ∧
      (p : ℝ) ≤ x := by
  sorry

end Mathoverflow511070
