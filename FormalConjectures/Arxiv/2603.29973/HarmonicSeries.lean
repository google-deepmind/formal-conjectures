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
# Series for $1 / \pi$ and $\zeta(3)$ with harmonic numbers

Sun conjectures variants of Ramanujan-type series in which the summands also carry harmonic
numbers $H_n$, or the second-order harmonic numbers $H_n^{(2)} = \sum_{i \le n} 1 / i^2$. The values
involve $1 / \pi$, $\pi$, logarithms and $\zeta(3)$. Each series below was checked numerically to
about 25 digits against the stated value.

*Reference:* [arxiv/2603.29973](https://arxiv.org/abs/2603.29973)
**Various conjectural series identities**
by *Zhi-Wei Sun*
-/

@[expose] public section

namespace Arxiv.«2603.29973»

open scoped Real

/-- The harmonic number $H_n$ as a real number. -/
noncomputable def H (n : ℕ) : ℝ := (harmonic n : ℝ)

/-- The second-order harmonic number $H_n^{(2)} = \sum_{i = 1}^n 1 / i^2$. -/
noncomputable def H2 (n : ℕ) : ℝ := ∑ i ∈ Finset.Icc 1 n, 1 / (i : ℝ) ^ 2

/-- Conjecture 3.1, first series. -/
@[category research open, AMS 11 33]
theorem harmonic_192_a : HasSum
    (fun k : ℕ => (Nat.centralBinom k : ℝ) ^ 2 * (Nat.choose (3 * k) k) / (-192) ^ k *
      ((5 * k + 1) * (H (2 * k) - H k) + (3 * k + 1) / (2 * k + 1)))
    (4 * Real.log 3 / (√3 * π)) := by
  sorry

/-- Conjecture 3.1, second series. -/
@[category research open, AMS 11 33]
theorem harmonic_192_b : HasSum
    (fun k : ℕ => (Nat.centralBinom k : ℝ) ^ 2 * (Nat.choose (3 * k) k) / (-192) ^ k *
      ((5 * k + 1) * (H (3 * k) - H k) + (4 * k + 3) / (6 * k + 3)))
    (4 * Real.log (64 / 3) / (3 * √3 * π)) := by
  sorry

/-- Conjecture 3.2, first series. -/
@[category research open, AMS 11 33]
theorem harmonic_1728_a : HasSum
    (fun k : ℕ => (Nat.centralBinom k : ℝ) ^ 2 * (Nat.choose (3 * k) k) / (-12) ^ (3 * k) *
      ((51 * k + 7) * (H (2 * k) + H k) - 3 * (13 * k + 7) / (2 * k + 1)))
    (-36 * √3 * Real.log 3 / π) := by
  sorry

/-- Conjecture 3.3, second series. -/
@[category research open, AMS 11 33]
theorem harmonic_8640_b : HasSum
    (fun k : ℕ => (Nat.centralBinom k : ℝ) ^ 2 * (Nat.choose (3 * k) k) / (-8640) ^ k *
      ((9 * k + 1) * (3 * H (3 * k) - H k) + 1 / (6 * k + 3)))
    (12 * Real.log (320 / 243) / (√15 * π)) := by
  sorry

/-- Conjecture 3.4, first series. -/
@[category research open, AMS 11 33]
theorem harmonic_12288_a : HasSum
    (fun k : ℕ => (Nat.centralBinom k : ℝ) ^ 2 * (Nat.choose (4 * k) (2 * k)) / (-12288) ^ k *
      ((28 * k + 3) * (H (2 * k) - H k) + (20 * k + 9) / (4 * k + 2)))
    (4 * Real.log 432 / (√3 * π)) := by
  sorry

/-- Conjecture 3.4, second series. -/
@[category research open, AMS 11 33]
theorem harmonic_12288_b : HasSum
    (fun k : ℕ => (Nat.centralBinom k : ℝ) ^ 2 * (Nat.choose (4 * k) (2 * k)) / (-12288) ^ k *
      ((28 * k + 3) * (H (4 * k) - H (2 * k)) + (8 * k + 5) / (4 * k + 2)))
    (8 * Real.log (16 / 3) / (√3 * π)) := by
  sorry

/-- Conjecture 3.5, with second-order harmonic numbers. -/
@[category research open, AMS 11 33]
theorem harmonic_12288_order_two : HasSum
    (fun k : ℕ => (Nat.centralBinom k : ℝ) ^ 2 * (Nat.choose (4 * k) (2 * k)) / (-12288) ^ k *
      ((28 * k + 3) * (36 * H2 (4 * k) - 9 * H2 (2 * k) - H2 k) + 12 / (4 * k + 1)))
    (16 * π / (3 * √3)) := by
  sorry

/-- Conjecture 3.6. -/
@[category research open, AMS 11 33]
theorem harmonic_3375 : HasSum
    (fun k : ℕ => (Nat.centralBinom k : ℝ) * (Nat.choose (3 * k) k) * (Nat.choose (6 * k) (3 * k)) /
      (-15) ^ (3 * k) * ((63 * k + 8) * (3 * H (2 * k) - 5 * H k) + (198 * k + 83) / (4 * k + 2)))
    (30 * √15 * Real.log 3 / π) := by
  sorry

/-- Conjecture 3.8. The sum over $k \ge 1$ is written over $k \ge 0$ with the index `k` replaced by
$k + 1$. -/
@[category research open, AMS 11 33]
theorem harmonic_zeta_three : HasSum
    (fun k : ℕ => ((21 * ((k : ℝ) + 1) - 8) * (2 * H (3 * (k + 1) - 1) - H k) -
        4 * (27 * ((k : ℝ) + 1) - 11) / (3 * (3 * ((k : ℝ) + 1) - 1))) /
      (((k : ℝ) + 1) ^ 3 * (Nat.centralBinom (k + 1) : ℝ) ^ 3))
    (3 * (riemannZeta 3).re) := by
  sorry

end Arxiv.«2603.29973»
