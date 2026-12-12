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
# Stieltjes's conjecture on roots of Legendre polynomials

Stieltjes's conjecture says that no two distinct Legendre polynomials share a nonzero root. A disk
analogue is Siegel's theorem on common roots of Bessel functions. Kadets and Mangoubi prove, with a
`2`-adic analytic method, that for a nonzero root `α` of `P_l` the set of `n` with `P_n(α) = 0` has
at most `2 l` elements.

*Reference:* [arxiv/2611.09312](https://arxiv.org/abs/2611.09312)
**Root sharing and `2`-adic interpolation for Legendre polynomials**
by *Borys Kadets and Dan Mangoubi*
-/

@[expose] public section

namespace Arxiv.«2611.09312»

/-- The Legendre polynomial `P_n`, evaluated at `x`, defined by Bonnet's recurrence
`(n + 2) P_{n+2}(x) = (2 n + 3) x P_{n+1}(x) - (n + 1) P_n(x)`. -/
noncomputable def legendreP : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, x => x
  | n + 2, x => ((2 * n + 3) * x * legendreP (n + 1) x - (n + 1) * legendreP n x) / (n + 2)

/-- **Stieltjes's conjecture.** No two distinct Legendre polynomials have a common nonzero root. -/
@[category research open, AMS 33]
theorem stieltjes_legendre_common_root {m n : ℕ} (hmn : m ≠ n) {x : ℝ} (hx : x ≠ 0) :
    ¬ (legendreP m x = 0 ∧ legendreP n x = 0) := by
  sorry

end Arxiv.«2611.09312»
