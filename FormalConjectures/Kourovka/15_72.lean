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
# Problem 15.72

by P. P. Pálfy

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 15.72.
-/

@[expose] public section

namespace Kourovka.«15.72»

/--
For a fixed prime $p$ does there exist a sequence of groups $P_n$ of order $p^n$ such that the
number of conjugacy classes $k(P_n)$ satisfies
$\lim_{n\to\infty} \log k(P_n)/\sqrt{n} = 0$?

The choice of the base of the logarithm (greater than $1$) does not affect the limit. J. M. Riedl
(J. Algebra, 218 (1999), 190–215) constructed $p$-groups for which the above limit is $2\log p$.
-/
@[category research open, question, AMS 20]
theorem kourovka_15_72 :
    ∀ p : ℕ, p.Prime →
      ∃ (P : ℕ → Type) (_ : ∀ n, Group (P n)),
        (∀ n, Nat.card (P n) = p ^ n) ∧
          Filter.Tendsto
            (fun n : ℕ => Real.log (Nat.card (ConjClasses (P n))) / Real.sqrt n)
            Filter.atTop (nhds 0) := by
  sorry

end Kourovka.«15.72»
