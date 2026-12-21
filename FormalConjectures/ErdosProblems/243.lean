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
# Erdős Problem 243

*Reference:* [erdosproblems.com/243](https://www.erdosproblems.com/243)
-/

@[expose] public section

open Filter

open scoped Topology

namespace Erdos243

/--
Let $a_1 < a_2 < \dots$ be a sequence of integers such that
$\lim_{n\to\infty} \frac{a_n}{a_{n-1}^2} = 1$ and $\sum \frac{1}{a_n} \in \mathbb{Q}$.

Then, for all sufficiently large $n \ge 1$, $a_n = a_{n-1}^2 - a_{n-1} + 1$.
-/
@[category research open, AMS 40]
theorem erdos_243 (a : ℕ → ℕ) (ha₀ : StrictMono a)
    (ha₁ : Tendsto (fun n ↦ (a n : ℝ) / a (n - 1) ^ 2) atTop (𝓝 1))
    (ha₂ : Summable ((1 : ℚ) / a ·)) :
      ∀ᶠ n in atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1 := by
  sorry

/--
Sublinear positive variation of the inverse product ratio forces eventual
Sylvester rigidity, under the hypotheses of Erdős Problem 243.
-/
@[category research solved, AMS 40, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-11-000039&version=1"]
theorem erdos_243.variants.eventually_sylvester_of_sublinear_pos_var
    (a : ℕ → ℕ) (ha : StrictMono a) (_hpos : ∀ n, 0 < a n)
    (htend : Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) atTop (𝓝 1))
    (hsum : Summable (fun n => (1 : ℚ) / (a n : ℚ)))
    (N0 : ℕ)
    (hvar : ∀ M : ℕ, ∃ n, M ≤ n ∧ 0 < n ∧
      (M : ℚ) * (∑ k ∈ Finset.range n,
        max 0 ((∏ i ∈ Finset.range (k + 1), ((a (N0 + i) : ℚ) ^ 2 / (a (N0 + i + 1) : ℚ))) -
               (∏ i ∈ Finset.range k, ((a (N0 + i) : ℚ) ^ 2 / (a (N0 + i + 1) : ℚ))))) ≤ (n : ℚ)) :
    ∀ᶠ n in atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1 := by
  sorry

/--
Exponential repulsion dichotomy: under the hypotheses of Erdős Problem 243,
either the sequence is eventually Sylvester, or
$|a_{n+1}/a_n^2 - 1| > q^{-n}$ eventually for every rational $q > 1$.
-/
@[category research solved, AMS 40, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-11-000039&version=1"]
theorem erdos_243.variants.eventually_sylvester_or_exp_repulsion
    (a : ℕ → ℕ) (ha : StrictMono a) (_hpos : ∀ n, 0 < a n)
    (htend : Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) atTop (𝓝 1))
    (hsum : Summable (fun n => (1 : ℚ) / (a n : ℚ))) :
    (∀ᶠ n in atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1) ∨
    (∀ q : ℚ, 1 < q → ∀ᶠ n in atTop,
      (1 : ℚ) / q ^ n < |(a (n + 1) : ℚ) / (a n : ℚ) ^ 2 - 1|) := by
  sorry

/--
Sharp floor-shift classification: for $c \ge 0$, there exist $\alpha > 1$
with $\sum_n 1/\lfloor \alpha^{2^n} + c \rfloor$ rational (summable over
$\mathbb{Q}$) if and only if $1/2 \le c < 3/2$.
-/
@[category research solved, AMS 40, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-11-000039&version=1"]
theorem erdos_243.variants.exists_rational_intFloor_add_const_iff_nonneg
    (c : ℝ) (hc0 : 0 ≤ c) :
    (∃ α : ℝ, 1 < α ∧
      Summable (fun n : ℕ =>
        (1 : ℚ) / ((Int.floor (α ^ (2 ^ n) + c) : ℤ) : ℚ))) ↔
    1 / 2 ≤ c ∧ c < 3 / 2 := by
  sorry

end Erdos243
