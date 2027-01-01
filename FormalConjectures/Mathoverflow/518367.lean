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
# Mathoverflow 518367: Non-real zeros of $\eta'(s)\pm\eta'(1-s)$

Let $\eta(s)=(1-2^{1-s})\zeta(s)$ be the Dirichlet eta function. Its derivative is
$\eta'(s)=(\log 2)\,2^{1-s}\zeta(s)+(1-2^{1-s})\zeta'(s)$.
The question asks whether every non-real zero of either $\eta'(s)+\eta'(1-s)$ or
$\eta'(s)-\eta'(1-s)$ lies on the critical line $\Re s=1/2$.

*References:*
- [mathoverflow/518367](https://mathoverflow.net/questions/518367).
- Asked by [*tianyi_ye*](https://mathoverflow.net/users/600188/tianyi-ye).
- [mathoverflow/93323](https://mathoverflow.net/questions/93323).
-/

@[expose] public section

namespace Mathoverflow518367

/-- The derivative of the Dirichlet eta function, given by the product rule away from $s=1$. -/
noncomputable def etaDeriv (s : ℂ) : ℂ :=
  (Real.log 2 : ℂ) * (2 : ℂ) ^ (1 - s) * riemannZeta s +
    (1 - (2 : ℂ) ^ (1 - s)) * deriv riemannZeta s

/-- Does every non-real zero of $\eta'(s)+\eta'(1-s)$ and of $\eta'(s)-\eta'(1-s)$ lie on the
critical line? -/
@[category research open, question, AMS 11 30]
theorem mathoverflow_518367 :
    ∀ s : ℂ, s.im ≠ 0 →
      (etaDeriv s + etaDeriv (1 - s) = 0 ∨ etaDeriv s - etaDeriv (1 - s) = 0) →
        s.re = 1 / 2 := by
  sorry

/-- Does every non-real zero of $\eta'(s)+\eta'(1-s)$ lie on the critical line? -/
@[category research open, question, AMS 11 30]
theorem mathoverflow_518367.variants.plus :
    ∀ s : ℂ, s.im ≠ 0 → etaDeriv s + etaDeriv (1 - s) = 0 → s.re = 1 / 2 := by
  sorry

/-- Does every non-real zero of $\eta'(s)-\eta'(1-s)$ lie on the critical line? -/
@[category research open, question, AMS 11 30]
theorem mathoverflow_518367.variants.minus :
    ∀ s : ℂ, s.im ≠ 0 → etaDeriv s - etaDeriv (1 - s) = 0 → s.re = 1 / 2 := by
  sorry

end Mathoverflow518367
