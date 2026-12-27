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
# Mathoverflow 491563: Perfect powers and log-convexity for central trinomial coefficients

The central trinomial coefficient $T_n$ is the coefficient of $x^n$ in $(x^2+x+1)^n$.
Zhi-Wei Sun conjectured that $T_n$ is never a perfect power for $n>1$, and that two sequences
of polynomials built from these coefficients are $q$-log-convex.

*References:*
- [mathoverflow/491563](https://mathoverflow.net/questions/491563).
- [OEIS A002426](https://oeis.org/A002426).
- [OEIS A329475](https://oeis.org/A329475).
- Asked by [*Zhi-Wei Sun*](https://mathoverflow.net/users/124654/zhi-wei-sun).
-/

@[expose] public section

namespace Mathoverflow491563

open Polynomial

/-- The central trinomial coefficient $T_n$, the coefficient of $x^n$ in $(x^2+x+1)^n$. -/
noncomputable def T (n : ℕ) : ℕ :=
  ((X ^ 2 + X + 1 : ℕ[X]) ^ n).coeff n

/-- The polynomial $S_n(q)=\sum_{k=0}^n\binom nk^2T_kT_{n-k}q^k$. -/
noncomputable def S (n : ℕ) : ℤ[X] :=
  ∑ k ∈ Finset.range (n + 1), C (((n.choose k) ^ 2 * T k * T (n - k) : ℕ) : ℤ) * X ^ k

/-- The polynomial $T_n(q)=\sum_{k=0}^n\binom nkT_kT_{n-k}q^k$. -/
noncomputable def Tpoly (n : ℕ) : ℤ[X] :=
  ∑ k ∈ Finset.range (n + 1), C ((n.choose k * T k * T (n - k) : ℕ) : ℤ) * X ^ k

/-- Conjecture 1. For every integer $n>1$, the central trinomial coefficient $T_n$ is not a
perfect power. -/
@[category research open, AMS 5 11]
theorem mathoverflow_491563 :
    ∀ n : ℕ, 1 < n → ¬ Nat.IsPerfectPower (T n) := by
  sorry

/-- Conjecture 2. The sequences $(S_n(q))_{n\ge4}$ and $(T_n(q))_{n\ge4}$ are $q$-log-convex:
for every $n\ge5$, all coefficients of $S_{n-1}(q)S_{n+1}(q)-S_n(q)^2$ and of
$T_{n-1}(q)T_{n+1}(q)-T_n(q)^2$ are nonnegative. -/
@[category research open, AMS 5 11]
theorem mathoverflow_491563.variants.q_log_convex :
    ∀ n : ℕ, 5 ≤ n → ∀ j : ℕ,
      0 ≤ (S (n - 1) * S (n + 1) - S n ^ 2).coeff j ∧
      0 ≤ (Tpoly (n - 1) * Tpoly (n + 1) - Tpoly n ^ 2).coeff j := by
  sorry

end Mathoverflow491563
