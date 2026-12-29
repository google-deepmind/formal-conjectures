/-
Copyright 2025 The Formal Conjectures Authors.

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
# Erdős Problem 176

*References:*
- [erdosproblems.com/176](https://www.erdosproblems.com/176)
- [Palomar cubic forcing bounds](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-12-000047&version=1).

The registered second-moment bounds give $N(k,2)\le50k^3$ for $k\ge2$.
Taking $c^2=1-1/(2k)$ in the square-root bound and using integrality of the
squared discrepancy gives $N(k,\sqrt{k})\le64k^5\le64^k$.
-/

@[expose] public section

namespace Erdos176

/-- Every $\pm1$ colouring of $\{1,\ldots,N\}$ has a $k$-term arithmetic progression
with nonzero common difference and discrepancy at least $\ell$. -/
def ForcesDiscrepancy (k : ℕ) (ℓ : ℝ) (N : ℕ) : Prop :=
  ∀ f : ℕ → ℤ, (∀ n, 1 ≤ n → n ≤ N → f n = 1 ∨ f n = -1) →
    ∃ a d : ℕ, 0 < d ∧ 1 ≤ a ∧ a + (k - 1) * d ≤ N ∧
      ℓ ≤ |((∑ i ∈ Finset.range k, f (a + i * d) : ℤ) : ℝ)|

/-- Is $N(k,2)$ at most exponential in $k\ge2$? The registered cubic bound answers yes. -/
@[category research solved, question, AMS 5 11]
theorem erdos_176_l_equals_2 :
    ∃ C : ℕ, 1 < C ∧ ∀ k : ℕ, 2 ≤ k → ForcesDiscrepancy k 2 (C ^ k) := by
  sorry

/-- Is $N(k,\sqrt{k})$ at most exponential in $k\ge1$? Integer-square rounding
in the registered second-moment bound answers yes. -/
@[category research solved, question, AMS 5 11]
theorem erdos_176_l_equals_sqrtk :
    ∃ C : ℕ, 1 < C ∧ ∀ k : ℕ, 1 ≤ k →
      ForcesDiscrepancy k (Real.sqrt k) (C ^ k) := by
  sorry

end Erdos176
