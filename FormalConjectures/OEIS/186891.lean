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
# OEIS A186891

The sequence A186891 lists the numbers $m$ such that the Stern polynomial $B(m, x)$ is
irreducible. The Stern polynomials are defined by $B(1, x) = 1$, $B(2n, x) = x B(n, x)$,
and $B(2n + 1, x) = B(n, x) + B(n + 1, x)$. Ulas and Ulas conjecture that every prime is
in this sequence, that is, that $B(p, x)$ is irreducible over the rationals for every prime $p$.

*References:*
- [OEIS A186891](https://oeis.org/A186891)
-/

@[expose] public section

namespace OeisA186891

open Polynomial

/-- The Stern polynomial $B(n, x) \in \mathbb{Q}[x]$, with $B(0, x) = 0$ unused. -/
noncomputable def stern : ℕ → Polynomial ℚ
  | 0 => 0
  | 1 => 1
  | n + 2 =>
    if (n + 2) % 2 = 0 then X * stern ((n + 2) / 2)
    else stern ((n + 2) / 2) + stern ((n + 2) / 2 + 1)
termination_by n => n
decreasing_by
  all_goals omega

/-- For every prime $p$, the Stern polynomial $B(p, x)$ is irreducible over $\mathbb{Q}$. -/
@[category research open, AMS 11 12]
theorem stern_prime_irreducible : ∀ p : ℕ, Nat.Prime p → Irreducible (stern p) := by
  sorry

end OeisA186891
