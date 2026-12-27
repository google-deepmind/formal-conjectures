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
# Mathoverflow 491762: $q$-log-convexity of polynomials generalizing Apéry numbers

Zhi-Wei Sun conjectured that the sequence of polynomials
$a_n(q)=\sum_{i,j=0}^n\binom ni^2\binom nj^2\binom{i+j}iq^{i+j}$ is $q$-log-convex.

*References:*
- [mathoverflow/491762](https://mathoverflow.net/questions/491762).
- [arXiv:2505.02767](https://arxiv.org/abs/2505.02767), Conjecture 1.1.
- Asked by [*Zhi-Wei Sun*](https://mathoverflow.net/users/124654/zhi-wei-sun).
-/

@[expose] public section

namespace Mathoverflow491762

open Polynomial

/-- The polynomial $a_n(q)=\sum_{i,j=0}^n\binom ni^2\binom nj^2\binom{i+j}iq^{i+j}$. -/
noncomputable def a (n : ℕ) : ℤ[X] :=
  ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
    C ((n.choose i : ℤ) ^ 2 * (n.choose j : ℤ) ^ 2 * ((i + j).choose i : ℤ)) * X ^ (i + j)

/-- The sequence $(a_n(q))_{n\ge0}$ is $q$-log-convex: for every positive integer $n$, all
coefficients of $a_{n-1}(q)a_{n+1}(q)-a_n(q)^2$ are nonnegative. -/
@[category research open, AMS 5 11]
theorem mathoverflow_491762 :
    ∀ n : ℕ, 0 < n → ∀ k : ℕ,
      0 ≤ (a (n - 1) * a (n + 1) - a n ^ 2).coeff k := by
  sorry

end Mathoverflow491762
