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
# Mathoverflow 498971

Let $W_p = \frac{2^p + 1}{3}$ where $p$ is an odd prime. Let $T_n(x)$ be the $n$-th Chebyshev
polynomial of the first kind. It is conjectured that for any odd prime $p$, $W_p$ is prime if
and only if $T_{W_p - 2}(3) \equiv 0 \pmod{W_p}$.

*References:*
- [mathoverflow/498971](https://mathoverflow.net/questions/498971)
-/

@[expose] public section

namespace Mathoverflow498971

open Polynomial

/-- The $n$-th Chebyshev polynomial of the first kind $T_n(x)$. -/
noncomputable def T (n : ℕ) : Polynomial ℤ := Chebyshev.T ℤ (n : ℤ)

/--
The conjecture states that for an odd prime $p$, $W_p = (2^p + 1) / 3$ is prime if and only if
the evaluation of the $(W_p - 2)$-th Chebyshev polynomial at 3 is divisible by $W_p$.
-/
@[category research open, AMS 11]
theorem wagstaff_primality_criterion (p : ℕ) (hp : p.Prime) (hodd : p ≠ 2) :
    let W := (2 ^ p + 1) / 3
    Nat.Prime W ↔ (T (W - 2)).eval 3 ≡ 0 [ZMOD W] := by
  sorry

end Mathoverflow498971
