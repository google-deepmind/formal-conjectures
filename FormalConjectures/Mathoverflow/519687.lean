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
# Mathoverflow 519687: Existence of the binary digit frequency of the square root of two

Let $\sqrt{2}-1=0.b_1b_2b_3\ldots$ be the binary expansion. It is unknown whether the average
$\frac1N\sum_{n=1}^N b_n$ converges to any real number. Convergence to $\frac12$ would mean that
$\sqrt{2}$ is simply normal in base $2$, but the question asks only whether some limit exists.

*References:*
- [mathoverflow/519687](https://mathoverflow.net/questions/519687).
- Asked by [*DURGA SHANKAR AAKODIA*](https://mathoverflow.net/users/583400/durga-shankar-aakodia).
- [Va17] J. Vandehey, *On the binary digits of $\sqrt{2}$*,
  [arXiv:1711.01722](https://arxiv.org/abs/1711.01722) (2017).
-/

@[expose] public section

namespace Mathoverflow519687

open Filter Topology

/-- Does the frequency of the digit $1$ among the first $N$ binary digits of $\sqrt{2}-1$
converge to a finite limit? -/
@[category research open, question, AMS 11]
theorem mathoverflow_519687 :
    ∃ d : ℝ, Tendsto
      (fun N : ℕ =>
        (∑ k ∈ Finset.range N, (NormalNumber.digitSeq 2 (Real.sqrt 2 - 1) k : ℝ)) / (N : ℝ))
      atTop (𝓝 d) := by
  sorry

end Mathoverflow519687
