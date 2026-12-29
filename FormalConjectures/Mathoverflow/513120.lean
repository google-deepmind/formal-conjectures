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
# Mathoverflow 513120

Must every even losing position in the subtract-a-prime-divisor game have at most two distinct
odd prime factors?

A token sits on an integer $n \ge 0$. A move replaces $n$ by $n - p$, where $p$ is a prime
divisor of $n$. Under normal play, $0$ and $1$ are losing positions, and for $n \ge 2$ the
position $n$ is losing if and only if $n - p$ is winning for every prime divisor $p$ of $n$.
All $150515307$ even $n \le 2^{29}$ with at least three distinct odd prime factors are winning
positions.

*References:*
- [mathoverflow/513120](https://mathoverflow.net/questions/513120)
-/

@[expose] public section

namespace Mathoverflow513120

/--
`IsLosing n` means that the player to move from $n$ loses in the subtract-a-prime-divisor game.
-/
def IsLosing : ℕ → Prop
  | 0 => True
  | 1 => True
  | n + 2 => ∀ p : ℕ, p.Prime → p ∣ (n + 2) → ¬ IsLosing (n + 2 - p)
termination_by n => n
decreasing_by
  have := Nat.Prime.two_le ‹p.Prime›
  omega

/-- The number $\omega_{\mathrm{odd}}(n)$ of distinct odd prime divisors of $n$. -/
def omegaOdd (n : ℕ) : ℕ := (n.primeFactors.filter Odd).card

/-- $4$ is a losing position: its only move is to $2$, which moves to $0$. -/
@[category test, AMS 11]
theorem isLosing_four : IsLosing 4 := by
  rw [show (4:ℕ) = 2 + 2 from rfl, IsLosing]
  intro p hp hdvd
  have hle : p ≤ 4 := Nat.le_of_dvd (by norm_num) hdvd
  have h2 := hp.two_le
  interval_cases p
  · rw [show (2 + 2 - 2 : ℕ) = 0 + 2 from rfl, IsLosing]
    intro h
    exact h 2 Nat.prime_two (by norm_num) (by rw [show (0 + 2 - 2 : ℕ) = 0 from rfl, IsLosing]; trivial)
  · exact absurd hdvd (by decide)
  · exact absurd hp (by decide)

/--
Question 1: is every even $n$ with $\omega_{\mathrm{odd}}(n) \ge 3$ a winning position?
-/
@[category research open, question, AMS 11 91]
theorem mathoverflow_513120 :
    ∀ n : ℕ, Even n → 3 ≤ omegaOdd n → ¬ IsLosing n := by
  sorry

end Mathoverflow513120
