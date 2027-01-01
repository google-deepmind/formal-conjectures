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
# Mathoverflow 515540

For an integer $n \ge 2$, let
$$a_n = \left\lfloor \frac{n}{\ln n} \right\rfloor \cdot (n \bmod \ln n),$$
where $x \bmod y = x - \lfloor x / y \rfloor y$ for real $x$ and $y$.
The author conjectures that $a_n < 1$ for infinitely many $n$. A stronger question is whether,
for every $\varepsilon > 0$, there are infinitely many $n$ with $a_n < \varepsilon$.

*References:*
- [mathoverflow/515540](https://mathoverflow.net/questions/515540), asked by user
  [*barak manos*](https://mathoverflow.net/users/27456/barak-manos).
-/

@[expose] public section

namespace Mathoverflow515540

/-- The quantity $\lfloor n / \ln n \rfloor \cdot (n \bmod \ln n)$, with the real remainder
$x \bmod y = x - \lfloor x / y \rfloor y$. -/
noncomputable def a (n : ℕ) : ℝ :=
  let x : ℝ := (n : ℝ) / Real.log n
  (⌊x⌋ : ℝ) * ((n : ℝ) - (⌊x⌋ : ℝ) * Real.log n)

/-- There are infinitely many integers $n \ge 2$ such that $a_n < 1$. -/
@[category research open, AMS 11]
theorem mathoverflow_515540 : {n : ℕ | 2 ≤ n ∧ a n < 1}.Infinite := by
  sorry

/-- Is it true that for every $\varepsilon > 0$ there are infinitely many integers $n \ge 2$
such that $a_n < \varepsilon$? -/
@[category research open, question, AMS 11]
theorem mathoverflow_515540.variants.arbitrarily_small :
    ∀ ε : ℝ, 0 < ε → {n : ℕ | 2 ≤ n ∧ a n < ε}.Infinite := by
  sorry

end Mathoverflow515540
