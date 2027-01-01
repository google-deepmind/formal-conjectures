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
# Mathoverflow 518195: Convergence of the series of sines of Chebyshev's function

Let $\psi(x)=\sum_{n\le x}\Lambda(n)$ be Chebyshev's function. The question asks whether
$\sum_{n\ge2}\sin(\psi(n))/n$ converges. Convergence is expressed through the ordered partial
sums, since the series need not converge absolutely.

*References:*
- [mathoverflow/518195](https://mathoverflow.net/questions/518195).
- Asked by [*tianyi_ye*](https://mathoverflow.net/users/600188/tianyi-ye).
-/

@[expose] public section

namespace Mathoverflow518195

/-- Do the partial sums $\sum_{n=2}^{N}\sin(\psi(n))/n$ converge to a finite real limit? -/
@[category research open, question, AMS 11 40]
theorem mathoverflow_518195 :
    ∃ L : ℝ, Filter.Tendsto
      (fun N : ℕ => ∑ n ∈ Finset.Icc 2 N, Real.sin (Chebyshev.psi (n : ℝ)) / (n : ℝ))
      Filter.atTop (nhds L) := by
  sorry

end Mathoverflow518195
