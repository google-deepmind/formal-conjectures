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

/-- The bound fails at $n=360$: the term for $m=352$ is $352+\tau(352)=364>362$. -/
@[category test, AMS 11]
theorem supremum_bound_fails_at_360 :
    ¬ ((⨆ m : Fin 360, (m : ℕ) + σ 0 m) ≤ 362) := by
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

/-- Every integer $n > 24$ satisfying $\max_{m < n}(m + \tau(m)) \le n + 2$ is divisible by $6$.
For $n > 42$ not divisible by $6$, the multiple $m = 6 \lfloor n / 6 \rfloor$ satisfies
$n - 5 \le m < n$ and has at least the eight distinct divisors $\{1, 2, 3, 6, q, 2q, 3q, 6q\}$
with $q = \lfloor n / 6 \rfloor \ge 7$, giving $m + \tau(m) \ge n + 3$. -/
@[category textbook, AMS 11]
theorem erdos_647.variants.six_dvd {n : ℕ} (hn : 24 < n)
    (h : ⨆ m : Fin n, (m : ℕ) + σ 0 m ≤ n + 2) : 6 ∣ n := by
  have hle : ∀ m (hm : m < n), m + m.divisors.card ≤ n + 2 := fun m hm ↦ by
    simpa [ArithmeticFunction.sigma_zero_apply] using
      (le_ciSup (Finite.bddAbove_range _) (⟨m, hm⟩ : Fin n)).trans h
  by_contra hndvd
  have hmod : n % 6 ≠ 0 := fun h0 ↦ hndvd (Nat.dvd_of_mod_eq_zero h0)
  by_cases h42 : n ≤ 42
  · rcases (by omega : n < 30 ∨ (30 < n ∧ n < 36) ∨ (36 < n ∧ n < 42)) with
      h30 | ⟨h1, _⟩ | ⟨h1, _⟩
    · have : (24 : ℕ).divisors.card = 8 := by decide
      have := hle 24 hn; omega
    · have : (30 : ℕ).divisors.card = 8 := by decide
      have := hle 30 h1; omega
    · have : (36 : ℕ).divisors.card = 9 := by decide
      have := hle 36 h1; omega
  · set q := n / 6
    let L : List ℕ := [1, 2, 3, 6, q, 2 * q, 3 * q, 6 * q]
    have hnodup : L.Nodup := by simp [L]; omega
    have hsub : L.toFinset ⊆ (6 * q).divisors := by
      intro d hd
      simp only [L, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hd
      rw [Nat.mem_divisors]
      refine ⟨?_, by omega⟩
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact one_dvd _
      · exact ⟨3 * q, by ring⟩
      · exact ⟨2 * q, by ring⟩
      · exact ⟨q, rfl⟩
      · exact ⟨6, mul_comm 6 q⟩
      · exact ⟨3, by ring⟩
      · exact ⟨2, by ring⟩
      · exact dvd_rfl
    have hcard : 8 ≤ (6 * q).divisors.card := calc
      8 = L.length := rfl
      _ = L.toFinset.card := (List.toFinset_card_of_nodup hnodup).symm
      _ ≤ (6 * q).divisors.card := Finset.card_le_card hsub
    have := hle (6 * q) (by omega)
    omega

/-- Refined divisor-template elimination forces every integer $n > 24$ satisfying
$\max_{m < n}(m + \tau(m)) \le n + 2$ to be divisible by $360$, with the four numbers
$(n - 12) / 12$, $(n - 6) / 6$, $(n - 4) / 4$, and $(n - 2) / 2$ all simultaneously prime. -/
@[category research solved, AMS 11,
  formal_proof using lean4 at
    "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-18-000131",
  formal_proof using lean4 at
    "https://github.com/Viking78Bot/erdos-oeis-number-theory-lean4/blob/0436bd4243a66844bdd76dae4811eb4c6f25e72f/Erdos647/DivisibilityAndCunningham.lean#L570"]
theorem erdos_647.variants.three_sixty_dvd_and_prime_quadruple {n : ℕ} (hn : 24 < n)
    (h : ⨆ m : Fin n, (m : ℕ) + σ 0 m ≤ n + 2) :
    360 ∣ n ∧
      ((n - 12) / 12).Prime ∧
      ((n - 6) / 6).Prime ∧
      ((n - 4) / 4).Prime ∧
      ((n - 2) / 2).Prime := by
  sorry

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
