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
# Mathoverflow 475415: Can P-recursive functions assume only prime values?

A function $f : \{0, 1, \dots\} \to \mathbb{R}$ is P-recursive if it satisfies
$$P_d(n) f(n + d) + P_{d-1}(n) f(n + d - 1) + \cdots + P_0(n) f(n) = 0, \qquad n \ge 0,$$
where each $P_i \in \mathbb{R}[n]$ and $P_d \ne 0$.
Richard Stanley asks whether every unbounded integer-valued P-recursive function takes a
composite value for infinitely many $n$. A second question asks the same for integer sequences
whose ordinary generating function satisfies an algebraic differential equation.

Since the sequences are integer-valued, we regard $f(n)$ as composite when $|f(n)|$ is composite.
Restricting to positive composite values would make $f(n) = -(n + 2)$ a trivial counterexample.
A variant restricts to positive-valued sequences.

*References:*
- [mathoverflow/475415](https://mathoverflow.net/questions/475415).
- Asked by [*Richard Stanley*](https://mathoverflow.net/users/2807/richard-stanley).
-/

@[expose] public section

namespace Mathoverflow475415

/-- An integer sequence is P-recursive if it satisfies a linear recurrence with real polynomial
coefficients whose leading polynomial is nonzero. -/
def IsPRecursive (f : ℕ → ℤ) : Prop :=
  ∃ (d : ℕ) (P : ℕ → Polynomial ℝ), P d ≠ 0 ∧
    ∀ n : ℕ, ∑ i ∈ Finset.range (d + 1), (P i).eval (n : ℝ) * (f (n + i) : ℝ) = 0

/-- An integer sequence is unbounded if its absolute values exceed every natural number. -/
def IsUnbounded (f : ℕ → ℤ) : Prop :=
  ∀ M : ℕ, ∃ n : ℕ, M < (f n).natAbs

/-- The ordinary generating function of $f$ satisfies a nontrivial algebraic differential
equation with real coefficients. -/
def IsDifferentiallyAlgebraic (f : ℕ → ℤ) : Prop :=
  ∃ (k : ℕ) (P : MvPolynomial (Fin (k + 2)) ℝ), P ≠ 0 ∧
    MvPolynomial.aeval
      (fun j : Fin (k + 2) =>
        if j.1 = 0 then (PowerSeries.X : PowerSeries ℝ)
        else ((fun F : PowerSeries ℝ => PowerSeries.derivative F))^[j.1 - 1]
          (PowerSeries.mk fun n => (f n : ℝ))) P = 0

/-- Does every unbounded integer-valued P-recursive function take a value whose absolute value
is composite for infinitely many indices? -/
@[category research open, question, AMS 11]
theorem mathoverflow_475415 :
    ∀ f : ℕ → ℤ, IsPRecursive f → IsUnbounded f →
      {n : ℕ | (f n).natAbs.Composite}.Infinite := by
  sorry

/-- Does every unbounded positive-valued P-recursive function take composite values for
infinitely many indices? -/
@[category research open, question, AMS 11]
theorem mathoverflow_475415.variants.positive :
    ∀ f : ℕ → ℤ, (∀ n, 0 < f n) → IsPRecursive f → IsUnbounded f →
      {n : ℕ | (f n).natAbs.Composite}.Infinite := by
  sorry

/-- Does every unbounded integer sequence with a differentially algebraic ordinary generating
function take a value whose absolute value is composite for infinitely many indices? -/
@[category research open, question, AMS 11]
theorem mathoverflow_475415.variants.differentially_algebraic :
    ∀ f : ℕ → ℤ, IsDifferentiallyAlgebraic f → IsUnbounded f →
      {n : ℕ | (f n).natAbs.Composite}.Infinite := by
  sorry

end Mathoverflow475415
