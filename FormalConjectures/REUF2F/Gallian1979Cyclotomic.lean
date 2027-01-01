/-
Copyright 2027 The Formal Conjectures Authors.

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
# Cyclotomic polynomials and nonstandard dice

Imported verbatim from [cmu-l3/reuF2F](https://github.com/cmu-l3/reuF2F) (MIT License, CMU L3 Lab, [arXiv:2610.27046](https://arxiv.org/abs/2610.27046)).

Authors: Joseph A. Gallian and David J. Rusin.
Origin: [University of Minnesota Duluth REU 1977](https://www.d.umn.edu/~jgallian/progbib.html).
Reference: J. A. Gallian and D. J. Rusin, *Cyclotomic polynomials and nonstandard dice*,
Discrete Math. **27** (1979), 245-259.
-/

@[expose] public section

noncomputable section

namespace REUF2F.Gallian1979Cyclotomic
open Polynomial

/-- The standard die of size `m`, with labels `1, 2, …, m`. -/
def standardDiePolynomial (m : ℕ) : ℤ[X] :=
  ∑ k ∈ Finset.Icc 1 m, X ^ k

/-- An `n`-dice game of dice-size `m`, expressed by equality of sum-generating
polynomials with `n` standard dice. -/
def IsNDiceGame (n m : ℕ) (dice : Fin n → ℤ[X]) : Prop :=
  (∀ i : Fin n,
    (∀ k : ℕ, 0 ≤ (dice i).coeff k) ∧ (dice i).coeff 0 = 0 ∧
      (dice i).Monic ∧ (dice i).eval 1 = (m : ℤ)) ∧
    ∏ i : Fin n, dice i = (standardDiePolynomial m) ^ n

/-- `P` is a solution die of dice-size `m` for some nontrivial dice game. -/
def IsSolutionDie (m : ℕ) (P : ℤ[X]) : Prop :=
  ∃ n : ℕ, 1 < n ∧ ∃ dice : Fin n → ℤ[X],
    IsNDiceGame n m dice ∧ ∃ i : Fin n, dice i = P

/-- **Unnumbered conjecture** (after Theorem 6, p. 254). Every label of a solution die of size
`m` is at most `m log m / (2 log 2) + 1`, with equality attainable for powers of two. -/
@[category research open, AMS 11 12]
theorem conjecture_largest_label_log_bound
    (m L : ℕ) (hm : 1 < m) (P : ℤ[X]) (hP : IsSolutionDie m P)
    (hL : 0 < P.coeff L) :
    (L : ℝ) ≤ (m : ℝ) * Real.log (m : ℝ) / (2 * Real.log 2) + 1 := by
  sorry

end REUF2F.Gallian1979Cyclotomic
