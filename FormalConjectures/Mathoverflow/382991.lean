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
# Mathoverflow 382991: Consecutive integers with both Euler totients 3-smooth

A positive integer is $3$-smooth if all of its prime factors are at most $3$, that is, if it
has the form $2^a3^b$. For example, $\varphi(323)=288$ and $\varphi(324)=108$ are both
$3$-smooth. This file asks whether there are infinitely many positive integers $n$ such that
$\varphi(n)$ and $\varphi(n+1)$ are both $3$-smooth.

*References:*
- [mathoverflow/382991](https://mathoverflow.net/questions/382991).
- Asked by [*Enzo Creti*](https://mathoverflow.net/users/524056/enzo-creti).
-/

@[expose] public section

namespace Mathoverflow382991

/-- Are there infinitely many positive integers $n$ for which both $\varphi(n)$ and
$\varphi(n+1)$ are $3$-smooth? -/
@[category research open, question, AMS 11]
theorem mathoverflow_382991 :
    {n : ℕ | 0 < n ∧
      (∃ a b : ℕ, n.totient = 2 ^ a * 3 ^ b) ∧
      (∃ a b : ℕ, (n + 1).totient = 2 ^ a * 3 ^ b)}.Infinite := by
  sorry

end Mathoverflow382991
