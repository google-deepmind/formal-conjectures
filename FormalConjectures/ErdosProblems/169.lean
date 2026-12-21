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
public import FormalConjectures.ErdosProblems.«138»
public import FormalConjectures.ErdosProblems.«3»

/-!
# Erdős Problem 169

*References:*
- [erdosproblems.com/169](https://www.erdosproblems.com/169)
- [Er80] Erdős, Paul, *A survey of problems in combinatorial number theory*.
  Ann. Discrete Math. 6 (1980), 89–115, p. 92.
- [Ge77] Gerver, Joseph L., *The sum of the reciprocals of a set of integers with no arithmetic
  progression of k terms*. Proc. Amer. Math. Soc. 62 (1977), 211–214.
-/

@[expose] public section

open Filter Topology
open scoped ENNReal

namespace Erdos169

/-- The reciprocal sum of a set of positive integers, allowing an infinite value. -/
noncomputable def reciprocalSum (A : Set ℕ) : ℝ≥0∞ :=
  ∑' n : A, ((n : ℕ) : ℝ≥0∞)⁻¹

/--
The supremum of the reciprocal sums over all sets of positive integers containing
no nontrivial arithmetic progression of length `k`.
-/
noncomputable def f (k : ℕ) : ℝ≥0∞ :=
  ⨆ (A : Set ℕ) (_ : 0 ∉ A) (_ : A.IsAPOfLengthFree k), reciprocalSum A

/-- Every admissible reciprocal sum is at most the defining supremum. -/
@[category API, AMS 5 11]
theorem reciprocalSum_le_f {k : ℕ} {A : Set ℕ} (h0 : 0 ∉ A) (hA : A.IsAPOfLengthFree k) :
    reciprocalSum A ≤ f k := by
  unfold f
  exact le_iSup_of_le A (le_iSup_of_le h0 (le_iSup_of_le hA le_rfl))

/--
Does $f(k)/\log W(k)$ tend to infinity as $k\to\infty$, where $W(k)$ is the
two-colour van der Waerden number?
-/
@[category research open, question, AMS 5 11]
theorem erdos_169 :
    Tendsto (fun k ↦ f k / ENNReal.ofReal (Real.log (Erdos138.W k))) atTop (𝓝 ⊤) := by
  sorry

/--
For every $k \geq 3$, the extremal reciprocal sum $f(k)$ is finite.
By Gerver [Ge77], finiteness for all these lengths is equivalent to Erdős Problem 3,
which has been solved.
-/
@[category research solved, AMS 5 11,
  conditional formal_proof using lean4 at
    "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-14-000016&version=1"
    assuming Erdos3.erdos_3]
theorem erdos_169.variants.finite_extremal_sums :
    ∀ k : ℕ, 3 ≤ k → f k < ⊤ := by
  sorry

/--
In [Er80], Erdős asks whether, for each $k \geq 3$ and $\varepsilon > 0$, the
reciprocal sum of any admissible set is below $\varepsilon$ when all its terms
are sufficiently large, uniformly over the set. The cutoff also handles the empty set.

The answer is yes. By the separated-block argument of Gerver [Ge77], this follows
from the affirmative solution of Erdős Problem 3.
-/
@[category research solved, question, AMS 5 11,
  conditional formal_proof using lean4 at
    "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-14-000016&version=1"
    assuming Erdos3.erdos_3]
theorem erdos_169.variants.uniform_tail :
    ∀ k : ℕ, 3 ≤ k → ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ A : Set ℕ, 0 ∉ A → A.IsAPOfLengthFree k →
        (∀ n ∈ A, N ≤ n) → reciprocalSum A < ENNReal.ofReal ε := by
  sorry

/--
Gerver [Ge77] proved that $f(k)\geq (1-o(1))k\log k$ as $k\to\infty$.
-/
@[category research solved, AMS 5 11]
theorem erdos_169.lower_bound :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop,
      ENNReal.ofReal ((1 - ε) * (k : ℝ) * Real.log k) ≤ f k := by
  sorry

/--
Can the lower bound $f(k)\geq \frac{1}{2}\log W(k)$ be improved to
$f(k)\geq c\log W(k)$ for some fixed $c>1/2$ and all sufficiently large $k$?
-/
@[category research open, question, AMS 5 11]
theorem erdos_169.variants.improve_half :
    ∃ c : ℝ, 1 / 2 < c ∧ ∀ᶠ k : ℕ in atTop,
      ENNReal.ofReal (c * Real.log (Erdos138.W k)) ≤ f k := by
  sorry

end Erdos169
