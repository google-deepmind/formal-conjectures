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
# Mathoverflow 511759: Distinct prime factors of linear recurrence sequences

Let $(a_n)_{n \ge 1}$ be a nonzero integer linear recurrence sequence whose minimal
characteristic polynomial $P$ has only simple roots and is non-degenerate: no ratio of two
distinct roots is a root of unity. If $P$ has at least two distinct roots and at least one root
of absolute value greater than $1$, it is conjectured that $\omega(|a_n|) \gg \log n$ for almost
all $n$, where $\omega$ counts distinct prime factors.
The characteristic polynomial is taken for the eventual behavior of the sequence, so that
finitely many exceptional initial terms do not introduce an additional zero root.

*References:*
- [mathoverflow/511759](https://mathoverflow.net/questions/511759).
- Asked by [*John C*](https://mathoverflow.net/users/577809/john-c).
- Järviniemi and Teräväinen, *Composite values of shifted exponentials*,
  Adv. Math. 429 (2023).
-/

@[expose] public section

namespace Mathoverflow511759

open Polynomial

/-- The polynomial $P$ in the shift operator eventually annihilates the sequence $u$:
$\sum_j P_j u(n+j) = 0$ for all sufficiently large $n$. -/
def EventuallyAnnihilates (P : ℚ[X]) (u : ℕ → ℤ) : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j * (u (n + j) : ℚ) = 0

/-- $P$ is the monic characteristic polynomial of minimal degree satisfied eventually by $u$.
Its roots are the nonzero characteristic roots in the exponential representation of $u$. -/
def IsMinimalCharPoly (P : ℚ[X]) (u : ℕ → ℤ) : Prop :=
  P.Monic ∧ EventuallyAnnihilates P u ∧
    ∀ Q : ℚ[X], Q ≠ 0 → EventuallyAnnihilates Q u → P.natDegree ≤ Q.natDegree

/-- For every nonzero, simple, non-degenerate integer linear recurrence sequence with at least
two distinct characteristic roots, one of which lies outside the unit circle, there is a constant
$C > 0$ such that $\omega(|a_n|) \ge C \log n$ for a set of indices of natural density one. -/
@[category research open, AMS 11]
theorem mathoverflow_511759 :
    ∀ a : ℕ → ℤ, (∃ n : ℕ, 1 ≤ n ∧ a n ≠ 0) →
      (∃ E : LinearRecurrence ℤ, E.IsSolution (fun n => a (n + 1))) →
      ∀ P : ℚ[X], IsMinimalCharPoly P (fun n => a (n + 1)) →
        (∀ z : ℂ, aeval z P = 0 → aeval z (derivative P) ≠ 0) →
        (∀ z w : ℂ, aeval z P = 0 → aeval w P = 0 → z ≠ w →
          ¬ ∃ r : ℕ, 0 < r ∧ z ^ r = w ^ r) →
        (∃ z w : ℂ, aeval z P = 0 ∧ aeval w P = 0 ∧ z ≠ w) →
        (∃ z : ℂ, aeval z P = 0 ∧ 1 < ‖z‖) →
        ∃ C : ℝ, 0 < C ∧
          Set.HasDensity
            {n : ℕ | 1 ≤ n ∧
              C * Real.log (n : ℝ) ≤ (ArithmeticFunction.cardDistinctFactors (a n).natAbs : ℝ)}
            1 := by
  sorry

end Mathoverflow511759
