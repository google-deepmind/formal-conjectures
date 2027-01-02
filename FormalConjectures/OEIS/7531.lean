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
# OEIS A007531

The sequence $a(n) = n(n-1)(n-2)$ corresponds to the number of injective
functions $f: \{1, 2, 3\} \to \{1, \dots, n\}$. Ed Pegg Jr. conjectured that
$n^3 - n = k!$ has solutions in natural numbers $n$ only for $n \in \{2, 3, 5, 9\}$.
This is equivalent to $n^3 = k! + n$.

*References:*
- [OEIS A007531](https://oeis.org/A007531)
-/

@[expose] public section

namespace OeisA007531

/--
The equation $n^3 = k! + n$ has solutions in natural numbers $n$
if and only if $n \in \{2, 3, 5, 9\}$.
-/
@[category research open, AMS 11]
theorem cube_sub_self_eq_factorial :
    ∀ n : ℕ, (∃ k : ℕ, n ^ 3 = Nat.factorial k + n) ↔ (n = 2 ∨ n = 3 ∨ n = 5 ∨ n = 9) := by
  sorry

end OeisA007531
