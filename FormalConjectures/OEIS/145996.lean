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
# Rational roots of a quintic family

For $k \in \mathbb{N}$ let
$$P_k(x) = (4k - k^2) + 5k^2 x + (20k - 20k^2)x^3 + (16 - 32k + 16k^2)x^5.$$
OEIS A145996 lists the $k$ for which $P_k$ has a rational root. The listed values are
$0, 1, 2, 4, 243$, and it is conjectured that this list is complete.

*References:*
- [OEIS A145996](https://oeis.org/A145996)
-/

@[expose] public section

open Polynomial

namespace OeisA145996

/-- The quintic $P_k(x) = (4k - k^2) + 5k^2 x + (20k - 20k^2)x^3 + (16 - 32k + 16k^2)x^5$. -/
noncomputable def P (k : ℕ) : Polynomial ℚ :=
  C ((4 : ℚ) * k - (k : ℚ) ^ 2) + C (5 * (k : ℚ) ^ 2) * X +
    C (20 * (k : ℚ) - 20 * (k : ℚ) ^ 2) * X ^ 3 +
    C (16 - 32 * (k : ℚ) + 16 * (k : ℚ) ^ 2) * X ^ 5

/-- The only natural numbers $k$ for which $P_k$ has a rational root are
$0, 1, 2, 4$ and $243$. -/
@[category research open, AMS 11 12]
theorem rational_root_iff (k : ℕ) :
    (∃ x : ℚ, (P k).eval x = 0) ↔ k ∈ ({0, 1, 2, 4, 243} : Set ℕ) := by
  sorry

end OeisA145996
