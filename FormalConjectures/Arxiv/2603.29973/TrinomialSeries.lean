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
# Series for $1 / \pi$ with generalized central trinomial coefficients

The generalized central trinomial coefficient $T_n(b, c)$ is the coefficient of $x^n$ in
$(x^2 + b \cdot x + c)^n$. Sun conjectures three series for $1 / \pi$ of a new type that involve
$\binom{2k}{k} \cdot T_k(b, c) \cdot T_{2k}(b', c')$, together with integrality statements for the
partial sums of the first two.

*Reference:* [arxiv/2603.29973](https://arxiv.org/abs/2603.29973)
**Various conjectural series identities**
by *Zhi-Wei Sun*
-/

@[expose] public section

open Polynomial
open scoped Real

namespace Arxiv.«2603.29973»

/-- The generalized central trinomial coefficient $T_n(b, c)$: the coefficient of $x^n$ in
$(x^2 + b \cdot x + c)^n$. -/
noncomputable def T (n : ℕ) (b c : ℤ) : ℤ :=
  ((X ^ 2 + C b * X + C c : ℤ[X]) ^ n).coeff n

/-- The first series of Conjecture 2.1. -/
@[category research open, AMS 11 33]
theorem series_one : HasSum
    (fun k : ℕ => (24 * k + 5 : ℝ) / ((76 : ℝ) ^ 2) ^ k *
      (((Nat.centralBinom k : ℤ) * T k 1 (-12) * T (2 * k) 8 (-3) : ℤ) : ℝ))
    (√(38 * (120 + 73 * √3)) / (6 * π)) := by
  sorry

/-- The second series of Conjecture 2.1. -/
@[category research open, AMS 11 33]
theorem series_two : HasSum
    (fun k : ℕ => (585 * k + 136 : ℝ) / (-(85 : ℝ) ^ 2) ^ k *
      (((Nat.centralBinom k : ℤ) * T k 8 (-9) * T (2 * k) 7 (-9) : ℤ) : ℝ))
    (85 * √255 / (6 * π)) := by
  sorry

/-- The third series of Conjecture 2.1. -/
@[category research open, AMS 11 33]
theorem series_three : HasSum
    (fun k : ℕ => (16 * k + 3 : ℝ) / (-(202 : ℝ) ^ 2) ^ k *
      (((Nat.centralBinom k : ℤ) * T k 19 (-20) * T (2 * k) 9 (-5) : ℤ) : ℝ))
    (43 * √101 / (75 * π)) := by
  sorry

/-- Part of Conjecture 2.2 (i): for $n > 1$ the partial sum of the first series, divided by
$n \cdot \binom{2n}{n}$, is a positive integer. The first $n$ terms are scaled by $76^{2 (n - 1)}$
before the binomial normalization. -/
@[category research open, AMS 11]
theorem integrality_one (n : ℕ) (hn : 1 < n) : ∃ z : ℤ, 0 < z ∧
    ∑ k ∈ Finset.range n, (24 * k + 5 : ℤ) * 76 ^ (2 * (n - 1 - k)) *
      ((Nat.centralBinom k : ℤ) * T k 1 (-12) * T (2 * k) 8 (-3)) =
    (n * Nat.centralBinom n : ℤ) * z := by
  sorry

/-- Part of Conjecture 2.3 (i): for $n > 0$ the alternating partial sum of the second series,
divided by $2 \cdot n \cdot \binom{2n}{n}$, is a positive integer. The first $n$ terms are scaled by
$85^{2 (n - 1)}$ before the binomial normalization. -/
@[category research open, AMS 11]
theorem integrality_two (n : ℕ) (hn : 0 < n) : ∃ z : ℤ, 0 < z ∧
    ∑ k ∈ Finset.range n, (-1 : ℤ) ^ k * (585 * k + 136) * 85 ^ (2 * (n - 1 - k)) *
      ((Nat.centralBinom k : ℤ) * T k 8 (-9) * T (2 * k) 7 (-9)) =
    (2 * n * Nat.centralBinom n : ℤ) * z := by
  sorry

end Arxiv.«2603.29973»
