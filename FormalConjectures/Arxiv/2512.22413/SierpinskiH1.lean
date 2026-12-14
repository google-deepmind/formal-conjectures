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
# Sierpiński's Hypothesis H1

Arrange the first $n^2$ positive integers in an $n \times n$ square, row by row. Sierpiński's
Hypothesis H1 (1958) states that for every $n \ge 2$ each row of this square contains a prime. The
hypothesis implies both Legendre's and Oppermann's conjectures. The paper verifies it for all
$n \le 10\,070\,368\,414$ and shows that for larger $n$ at least a quarter of the rows contain a
prime.

*Reference:* [arxiv/2512.22413](https://arxiv.org/abs/2512.22413)
**Sierpiński's Hypothesis H1**
by *Matt Visser*
-/

@[expose] public section

namespace Arxiv.«2512.22413»

/-- **Sierpiński's Hypothesis H1**: for every $n \ge 2$, each row $k$ of the $n \times n$ square,
which consists of the integers $(k - 1) \cdot n + 1, \dots, k \cdot n$, contains a prime. -/
@[category research open, AMS 11]
theorem sierpinski_hypothesis_H1 (n : ℕ) (hn : 2 ≤ n) (k : ℕ) (hk : k ∈ Finset.Icc 1 n) :
    ∃ p, p.Prime ∧ (k - 1) * n < p ∧ p ≤ k * n := by
  sorry

end Arxiv.«2512.22413»
