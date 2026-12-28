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
# MathOverflow 22: squares whose decimal digits are only $0$ and $1$

*References:*
- [MathOverflow 22](https://mathoverflow.net/questions/22)
  **Can $N^2$ have only digits 0 and 1, other than $N = 10^k$?**

Pablo Solis asked whether there is a positive integer $N$, not of the form $10^k$, such that every
decimal digit of $N^2$ is $0$ or $1$. The powers $10^k$ give the squares $10^{2k}$, whose digits
are a single $1$ followed by zeros. A computer search reported on the thread found no other
example up to about $10^{24}$, and a later comment reports a search up to $10^{32}$.
-/

@[expose] public section

namespace Mathoverflow22

/--
Is there a positive integer $N$, not of the form $10^k$, such that the decimal digits of $N^2$
are all $0$'s and $1$'s?

The statement below is the expected negative answer: if $N > 0$ and every decimal digit of
$N^2$ is $0$ or $1$, then $N = 10^k$ for some $k$.
-/
@[category research open, question, AMS 11]
theorem mathoverflow_22 :
    ∀ N : ℕ, 0 < N → (∀ d ∈ Nat.digits 10 (N ^ 2), d = 0 ∨ d = 1) → ∃ k : ℕ, N = 10 ^ k := by
  sorry

end Mathoverflow22
