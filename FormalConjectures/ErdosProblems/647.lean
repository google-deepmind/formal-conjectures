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
# Erdős Problem 647

*Reference:* [erdosproblems.com/647](https://www.erdosproblems.com/647)
-/

@[expose] public section

namespace Erdos647

open Filter ArithmeticFunction.sigma

/-- Let $\tau(n)$ count the number of divisors of $n$. Is there some $n > 24$ such that
$$
  \max_{m < n}(m + \tau(m)) \leq n + 2?
$$ -/
@[category research open, question, AMS 11]
theorem erdos_647 : ∃ n > 24, ⨆ m : Fin n, m + σ 0 m ≤ n + 2 := by
  sorry

/-- This is true for $n = 24$. -/
@[category research solved, AMS 11]
theorem erdos_647.variants.twenty_four : ⨆ m : Fin 24, (m : ℕ) + σ 0 m ≤ 26 := by
  exact ciSup_le <| by decide

/-- At $n=360$ the quotients $(n-d)/d$ for $d=12,6,4,2$ are all prime.
Nevertheless $m=352$ gives $m+\tau(m)=364>362$. -/
@[category test, AMS 11]
theorem prime_quotients_not_sufficient :
    ((360 - 12) / 12 : ℕ).Prime ∧ ((360 - 6) / 6 : ℕ).Prime ∧
      ((360 - 4) / 4 : ℕ).Prime ∧ ((360 - 2) / 2 : ℕ).Prime ∧
      ¬ (⨆ m : Fin 360, (m : ℕ) + σ 0 m) ≤ 362 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  intro h
  have hle : ∀ m : ℕ, m < 360 → m + m.divisors.card ≤ 362 := fun m hm ↦ by
    simpa [ArithmeticFunction.sigma_zero_apply] using
      (le_ciSup (Finite.bddAbove_range _) (⟨m, hm⟩ : Fin 360)).trans h
  let D : Finset ℕ := {1, 2, 4, 8, 11, 16, 22, 32, 44, 88, 176, 352}
  have hD : D ⊆ (352 : ℕ).divisors := by
    intro d hd
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at hd
    rw [Nat.mem_divisors]
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num
  have hc : D.card = 12 := by decide
  have hbound := (Nat.add_le_add_left (Finset.card_le_card hD) 352).trans (hle 352 (by decide))
  rw [hc] at hbound
  exact (by decide : ¬ 352 + 12 ≤ (362 : ℕ)) hbound

/-- Erdős says 'it is extremely doubtful' that there are infinitely many such $n$, and in
fact suggests that
$$
  lim_{n\to\infty} \max_{m < n}(\tau(m) + m − n) = \infty.
$$ -/
@[category research open, question, AMS 11]
theorem erdos_647.variants.lim :
    atTop.Tendsto (fun n ↦ ⨆ m : Fin n, σ 0 m + m - n) atTop := by
  sorry

/-- Erdős says it 'seems certain' that for every $k$ there are infinitely many $n$
for which
$$
  \max_{n−k < m < n}(m + \tau(m)) ≤ n + 2.
$$ -/
@[category research open, question, AMS 11]
theorem erdos_647.variants.infinite :
    ∀ k, { n | ⨆ m : Set.Ioo (n - k) n, ↑m + σ 0 m ≤ n + 2 }.Infinite := by
  sorry

end Erdos647
