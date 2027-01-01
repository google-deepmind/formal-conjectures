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
# Erdős Problem 155

*Reference:* [erdosproblems.com/155](https://www.erdosproblems.com/155)
-/

@[expose] public section

open Filter

namespace Erdos155

/--
Let $F(N)$ be the size of the largest Sidon subset of $\{1, \dots, N\}$.
-/
noncomputable abbrev F (N : ℕ) : ℕ := Finset.maxSidonSubsetCard (Finset.Icc 1 N)

/--
Is it true that for every $k \geq 1$ we have
$$
F(N + k) \leq F(N) + 1
$$
for all sufficiently large $N$?
-/
@[category research open, question, AMS 5]
theorem erdos_155 : ∀ k ≥ 1, ∀ᶠ N in atTop, F (N + k) ≤ F N + 1 := by
  sorry

/--
This may even hold with $k\approx \epsilon N^{1/2}$.

Is there a fixed $\epsilon > 0$ such that, for all sufficiently large $N$,
$F(N+k)\leq F(N)+1$ for every integer $1\leq k\leq\epsilon\sqrt N$?
-/
@[category research open, question, AMS 5]
theorem erdos_155.variants.sqrt_increment :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ N : ℕ in atTop,
      ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ ε * Real.sqrt N → F (N + k) ≤ F N + 1 := by
  sorry

/-- A uniform square-root increment bound implies the bound for every fixed $k$. -/
@[category API, AMS 5]
theorem fixed_increment_of_sqrt_increment
    (ε : ℝ) (hε : 0 < ε)
    (h : ∀ᶠ N : ℕ in atTop,
      ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ ε * Real.sqrt N → F (N + k) ≤ F N + 1) :
    ∀ k ≥ 1, ∀ᶠ N in atTop, F (N + k) ≤ F N + 1 := by
  intro k hk
  have hlim : Tendsto (fun N : ℕ ↦ ε * Real.sqrt N) atTop atTop :=
    Tendsto.const_mul_atTop hε (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [h, hlim.eventually_ge_atTop (k : ℝ)] with N hN hkN
  exact hN k hk hkN

end Erdos155
