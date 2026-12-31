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
# Ordering a set to give distinct sums in a cyclic group

Wenxu Lu, Guanghui Wang and Zhiwei Zhang, *A dense Hall–Paige conjecture*.

*References:*
- [arXiv:2612.44549v1, Conjecture 8.13](https://arxiv.org/pdf/2612.44549v1#page=27)
-/

@[expose] public section

namespace Arxiv.«2612.44549»

/--
Conjecture 8.13. For every $\varepsilon > 0$ and all sufficiently large $n$, let
$1 \le k < n$. Suppose a sequence $x_1,\ldots,x_k$ in $\mathbb Z/n\mathbb Z$ takes
at least $(1/2+\varepsilon)n$ distinct values. Repetitions are allowed.
Every $k$-element subset $Y$ of this group admits an ordering $y_1,\ldots,y_k$
such that the sums $x_i+y_i$ are pairwise distinct.
-/
@[category research open, AMS 5 11]
theorem distinct_sums :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop, ∀ k : ℕ, 1 ≤ k → k < n →
      ∀ x : Fin k → ZMod n, (1 / 2 + ε) * n ≤ (Finset.univ.image x).card →
        ∀ Y : Finset (ZMod n), Y.card = k →
          ∃ y : Fin k ≃ ↥Y, Function.Injective fun i ↦ x i + (y i).val := by
  sorry

end Arxiv.«2612.44549»
