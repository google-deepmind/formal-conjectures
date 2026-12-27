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
# Mathoverflow 515847: Signed sums of positive integer sequences

Let $a_1,a_2,\ldots$ be positive integers. Suppose that $\sum_{n\ge
1}\min_{k\in\mathbb{Z}}|a_n-\lambda k|=\infty$ for every real $\lambda>1$, and that
$\limsup_{n\to\infty}a_n/(a_1+\cdots+a_{n-1})<1$. It is conjectured that for all sufficiently large
$n$, some choice of signs makes $|\sum_{i=1}^n\varepsilon_i a_i|\le 1$.

*References:*
- [mathoverflow/515847](https://mathoverflow.net/questions/515847).
- Asked by [*John C*](https://mathoverflow.net/users/577809/john-c).
- [Erdős Problem 254](https://www.erdosproblems.com/254).
-/

@[expose] public section

namespace Mathoverflow515847

open Filter

/-- The distance from $x$ to the set of integer multiples of $\lambda$. -/
noncomputable def distanceToMultiples (x lam : ℝ) : ℝ :=
  ⨅ k : ℤ, |x - lam * (k : ℝ)|

/-- The ratio $a_{n+2}/(a_1+\cdots+a_{n+1})$ for a sequence $a$, where $a_k$ is stored as
$a(k-1)$. -/
noncomputable def ratio (a : ℕ → ℕ) (n : ℕ) : ℝ :=
  (a (n + 1) : ℝ) / ∑ i ∈ Finset.range (n + 1), (a i : ℝ)

/-- Under the divergence and growth hypotheses, every sufficiently long initial segment of a
sequence of positive integers admits a signed sum of absolute value at most $1$.
The sequence is indexed from $0$. -/
@[category research open, AMS 11]
theorem mathoverflow_515847 :
    ∀ a : ℕ → ℕ, (∀ n, 0 < a n) →
      (∀ lam : ℝ, 1 < lam → ¬ Summable (fun n => distanceToMultiples (a n) lam)) →
      limsup (fun n => (ratio a n : EReal)) atTop < 1 →
      ∀ᶠ n : ℕ in atTop, ∃ ε : Fin n → ℤ,
        (∀ i, ε i = 1 ∨ ε i = -1) ∧
          |∑ i : Fin n, ε i * (a i : ℤ)| ≤ 1 := by
  sorry

end Mathoverflow515847
