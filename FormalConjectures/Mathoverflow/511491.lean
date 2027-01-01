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
# Mathoverflow 511491: A sharp uniform lower bound for the nth composite number

Let $A_n$ be the $n$th composite number, with $A_1 = 4$, and let $c_i$ be the coefficients of
its asymptotic expansion
$$A_n = n \left(1 + \sum_{i=1}^k \frac{c_i}{\log^i n}\right) + o\left(\frac{n}{\log^k n}\right).$$
For $k \ge 2$, define
$$S_k(n,m) = \sum_{i=2}^k \frac{1}{\log^i n} \sum_{j=1}^{i-1}
  c_{i-j} \binom{i-1}{j} \log^j m.$$
The conjecture is that for every $k \ge 3$ and all integers $2 \le m \le n$,
$$A_{\lfloor n/m \rfloor} - \frac{A_n}{m} \ge \frac{n}{m} S_k(n,m) - S_k(2,2) + 1.$$
Equality holds at $(n,m) = (2,2)$.

*References:*
- [mathoverflow/511491](https://mathoverflow.net/questions/511491).
- Asked by [*John C*](https://mathoverflow.net/users/577809/john-c).
-/

@[expose] public section

namespace Mathoverflow511491

open Filter Asymptotics

/-- The $n$th composite number for $n \ge 1$, so that $A_1 = 4$. -/
noncomputable def A (n : ℕ) : ℕ :=
  Nat.nth (fun x : ℕ => 1 < x ∧ ¬ x.Prime) (n - 1)

/-- The coefficients $c_i$ give the asymptotic expansion of $A_n$ in powers of $1/\log n$. -/
def IsAsymptoticCoefficients (c : ℕ → ℝ) : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    (fun n : ℕ => (A n : ℝ) -
      (n : ℝ) * (1 + ∑ i ∈ Finset.Icc 1 k, c i / Real.log (n : ℝ) ^ i)) =o[atTop]
      (fun n : ℕ => (n : ℝ) / Real.log (n : ℝ) ^ k)

/-- The truncated expansion $S_k(n,m)$. -/
noncomputable def S (c : ℕ → ℝ) (k n m : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc 2 k, (1 / Real.log (n : ℝ) ^ i) *
    ∑ j ∈ Finset.Icc 1 (i - 1),
      c (i - j) * ((i - 1).choose j : ℝ) * Real.log (m : ℝ) ^ j

/-- For every $k \ge 3$ and all integers $2 \le m \le n$, the difference
$A_{\lfloor n/m \rfloor} - A_n/m$ satisfies the lower bound normalized at $(2,2)$. -/
@[category research open, AMS 11]
theorem mathoverflow_511491 :
    ∀ c : ℕ → ℝ, IsAsymptoticCoefficients c →
      ∀ k : ℕ, 3 ≤ k → ∀ n m : ℕ, 2 ≤ m → m ≤ n →
        (A (n / m) : ℝ) - (A n : ℝ) / (m : ℝ) ≥
          (n : ℝ) / (m : ℝ) * S c k n m - S c k 2 2 + 1 := by
  sorry

end Mathoverflow511491
