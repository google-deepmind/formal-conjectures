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
# Mathoverflow 516232: Recurrences for zero-sum counts of linear recurrence sequences

Let $(a_n)_{n \ge 1}$ be a sequence of positive integers satisfying a linear recurrence with
constant integer coefficients, and let $P$ be the characteristic polynomial of its minimal
recurrence. For a finite set $D \subseteq \mathbb{Z}$, let
$$S_n(D) = \#\left\{(\varepsilon_1, \ldots, \varepsilon_n) \in D^n :
  \sum_{i=1}^n \varepsilon_i a_i = 0\right\}.$$
It is conjectured that $(S_n(D))_{n \ge 1}$ satisfies a constant-coefficient linear recurrence
for every finite $D$ if and only if $P$ has no roots on the unit circle, every root outside the
unit circle is simple, and the ratio of any two roots outside the unit circle is a root of unity.

*References:*
- [mathoverflow/516232](https://mathoverflow.net/questions/516232).
- Asked by [*John C*](https://mathoverflow.net/users/577809/john-c).
- Chalebgwa and Szalay, *Representations with $k$-generalized Fibonacci numbers*,
  [arXiv:2608.23193](https://arxiv.org/abs/2608.23193).
-/

@[expose] public section

namespace Mathoverflow516232

open Polynomial

/-- The polynomial $P$ in the shift operator annihilates the sequence $u$:
$\sum_j P_j u(n+j) = 0$ for every $n$. -/
def Annihilates (P : ℚ[X]) (u : ℕ → ℤ) : Prop :=
  ∀ n : ℕ, ∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j * (u (n + j) : ℚ) = 0

/-- $P$ is the monic characteristic polynomial of minimal degree of the sequence $u$. -/
def IsMinimalCharPoly (P : ℚ[X]) (u : ℕ → ℤ) : Prop :=
  P.Monic ∧ Annihilates P u ∧
    ∀ Q : ℚ[X], Q ≠ 0 → Annihilates Q u → P.natDegree ≤ Q.natDegree

/-- The number of tuples $(\varepsilon_1, \ldots, \varepsilon_n) \in D^n$ with
$\sum_{i=1}^n \varepsilon_i a_i = 0$. -/
def S (a : ℕ → ℤ) (D : Finset ℤ) (n : ℕ) : ℕ :=
  (Fintype.piFinset (fun _ : Fin n => D)).filter
    (fun ε => ∑ i : Fin n, ε i * a (i.val + 1) = 0) |>.card

/-- The sequence $u$ is C-finite: from some point on, it satisfies a linear recurrence with
constant complex coefficients. This is equivalent to rationality of its generating function. -/
def IsCFinite (u : ℕ → ℕ) : Prop :=
  ∃ (E : LinearRecurrence ℂ) (N : ℕ),
    ∀ n : ℕ, N ≤ n →
      (u (n + E.order) : ℂ) = ∑ i : Fin E.order, E.coeffs i * (u (n + i.val) : ℂ)

/-- The counts $S_n(D)$ are C-finite for every finite $D \subseteq \mathbb{Z}$ if and only if
the minimal characteristic polynomial has no roots on the unit circle, all its roots outside the
unit circle are simple, and the ratios of any two such roots are roots of unity. -/
@[category research open, AMS 5 11]
theorem mathoverflow_516232 :
    ∀ a : ℕ → ℤ, (∀ n : ℕ, 1 ≤ n → 0 < a n) →
      (∃ E : LinearRecurrence ℤ, E.IsSolution (fun n => a (n + 1))) →
      ∀ P : ℚ[X], IsMinimalCharPoly P (fun n => a (n + 1)) →
        ((∀ D : Finset ℤ, IsCFinite (S a D)) ↔
          ((∀ z : ℂ, aeval z P = 0 → ‖z‖ ≠ 1) ∧
           (∀ z : ℂ, aeval z P = 0 → 1 < ‖z‖ → aeval z (derivative P) ≠ 0) ∧
           (∀ z w : ℂ, aeval z P = 0 → aeval w P = 0 → 1 < ‖z‖ → 1 < ‖w‖ →
             ∃ r : ℕ, 0 < r ∧ (z / w) ^ r = 1))) := by
  sorry

end Mathoverflow516232
