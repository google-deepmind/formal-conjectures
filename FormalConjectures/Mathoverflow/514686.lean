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
# Mathoverflow 514686: Algebraic degree of a constant defined by a logarithmic cosine integral

Let $n>1$ be an odd integer and let $\alpha_n>1$ be the real number satisfying
$$\int_0^\pi \log(\alpha_n+\cos^n x)\,dx=0.$$
The conjecture states that $[\mathbb{Q}(\alpha_n):\mathbb{Q}]=\binom{n-1}{(n-1)/2}$.
The condition $\alpha_n>1$ is recorded in the source and ensures that the logarithm is evaluated
on positive real numbers. For $\alpha>1$ the integral is strictly increasing in $\alpha$, so there
is at most one such constant.

*References:*
- [mathoverflow/514686](https://mathoverflow.net/questions/514686).
- Asked by [*John C*](https://mathoverflow.net/users/577809/john-c).
-/

@[expose] public section

namespace Mathoverflow514686

/-- For every odd $n>1$, the real number $\alpha>1$ defined by
$\int_0^\pi\log(\alpha+\cos^n x)\,dx=0$ has degree $\binom{n-1}{(n-1)/2}$ over $\mathbb{Q}$. -/
@[category research open, AMS 11 33]
theorem mathoverflow_514686 (n : ℕ) (hn : 1 < n) (hodd : Odd n) (α : ℝ) (hα : 1 < α)
    (hint : (∫ x in (0 : ℝ)..Real.pi, Real.log (α + Real.cos x ^ n)) = 0) :
    Module.finrank ℚ (IntermediateField.adjoin ℚ {α}) = (n - 1).choose ((n - 1) / 2) := by
  sorry

end Mathoverflow514686
