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
public import FormalConjectures.Wikipedia.Goormaghtigh

/-!
# Mathoverflow 516812

Does every base $b \geq 2$ have a composite repunit that becomes prime when exactly one of its
internal digits is changed from $1$ to $0$?

The repunit $R_n(b)$ consists of $n$ digits equal to $1$ in base $b$. Changing the digit in
position $k$, where $1 \leq k \leq n - 2$, gives $R_n(b) - b^k$.

*References:*
- [mathoverflow/516812](https://mathoverflow.net/questions/516812), asked by user
  [*何沛轩*](https://mathoverflow.net/users/563102/%e4%bd%95%e6%b2%9b%e8%bd%a9).
- [OEIS A034093](https://oeis.org/A034093)
- [OEIS A065083](https://oeis.org/A065083)
-/

@[expose] public section

namespace Mathoverflow516812

/-- For every base $b \geq 2$, is there a composite repunit $R_n(b)$ and an internal position
$k$ such that $R_n(b) - b^k$ is prime? -/
@[category research open, question, AMS 11]
theorem mathoverflow_516812 :
    ∀ b : ℕ, 2 ≤ b → ∃ n k : ℕ, 3 ≤ n ∧ 1 ≤ k ∧ k ≤ n - 2 ∧
      (Goormaghtigh.repunit b n).Composite ∧
      (Goormaghtigh.repunit b n - b ^ k).Prime := by
  sorry

end Mathoverflow516812
