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
# Mathoverflow 383495: Small primes modulo which $x^n-x-1$ is irreducible

Selmer proved in 1956 that $x^n-x-1$ is irreducible over $\mathbb Q$ for every integer $n>1$.
Zhi-Wei Sun asked whether, for every such $n$, there is a prime $p<n(n+3)/2$ modulo which
$x^n-x-1$ is irreducible. For $n=20$, the least such prime is $229$, while $20\cdot 23/2=230$.

*References:*
- [mathoverflow/383495](https://mathoverflow.net/questions/383495).
- Asked by [*Zhi-Wei Sun*](https://mathoverflow.net/users/124654/zhi-wei-sun).
- [OEIS A223934](https://oeis.org/A223934).
- [Se56] E. S. Selmer, *On the irreducibility of certain trinomials*, Math. Scand. 4 (1956),
  287–302.
-/

@[expose] public section

namespace Mathoverflow383495

open Polynomial

/-- For every integer $n>1$, is there a prime $p<n(n+3)/2$ such that $x^n-x-1$ is
irreducible modulo $p$? -/
@[category research open, question, AMS 11 12]
theorem mathoverflow_383495 :
    ∀ n : ℕ, 1 < n → ∃ p : ℕ, p.Prime ∧ 2 * p < n * (n + 3) ∧
      Irreducible (X ^ n - X - 1 : Polynomial (ZMod p)) := by
  sorry

end Mathoverflow383495
