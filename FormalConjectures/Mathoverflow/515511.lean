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
# Alternating sums weighted by prime gaps

*References:*
- [QMC, MathOverflow 515511](https://mathoverflow.net/questions/515511)
-/

@[expose] public section

namespace Mathoverflow515511

open Filter Topology

/--
Let $p_n$ be the $n$-th prime, with $p_1=2$, and put $g_n=p_{n+1}-p_n$.
Does $\sum_{n\ge 3}(-1)^n/(n g_n^\alpha \log\log n)$ converge for every real
$\alpha>1$? This is ordinary convergence in index order, with natural logarithms.
Unlike the weighted prime gaps variant of Erdős problem 15, the exponent on the
gap varies and the exponent on the iterated logarithm is fixed at one.
-/
@[category research open, question, AMS 11 40]
theorem alternating_prime_gaps :
    ∀ α > (1 : ℝ), ∃ l : ℝ, Tendsto (fun N ↦ ∑ k ∈ Finset.range N,
      (-1 : ℝ) ^ (k + 3) / ((k + 3 : ℝ) * (primeGap (k + 2) : ℝ) ^ α *
        Real.log (Real.log (k + 3)))) atTop (𝓝 l) := by
  sorry

end Mathoverflow515511
