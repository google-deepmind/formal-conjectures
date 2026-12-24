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
# The Jumping Champion Conjecture

A *jumping champion* for $x$ is a positive integer that occurs most frequently as a difference
between consecutive primes not exceeding $x$; there may be several jumping champions for the same
$x$. The term was coined by J. H. Conway in 1993. Odlyzko, Rubinstein and Wolf (1999) conjectured
that the jumping champions greater than $1$ are exactly $4$ and the primorials
$2, 6, 30, 210, 2310, \dots$. Under a quantitative form of the prime $k$-tuple conjecture, Erdős and
Straus (1980) proved that the jumping champions tend to infinity.

*References:*
- [MathWorld: Jumping Champion](https://mathworld.wolfram.com/JumpingChampion.html)
- [The Prime Glossary: jumping champion](https://primes.utm.edu/glossary/page.php?sort=JumpingChampion)
- [OEIS A121069](https://oeis.org/A121069)
-/

@[expose] public section

namespace JumpingChampion

/-- The number of pairs of consecutive primes $p < q \le x$ with $q - p = d$. -/
def gapCount (x d : ℕ) : ℕ :=
  (((Finset.range (x + 1)) ×ˢ (Finset.range (x + 1))).filter fun (p, q) =>
    p.Prime ∧ q.Prime ∧ p < q ∧ (∀ r ∈ Finset.Ioo p q, ¬ r.Prime) ∧ q - p = d).card

/-- $d$ is a *jumping champion* for $x$ if $d \ge 1$ occurs as a gap between consecutive primes
$\le x$ at least as often as every other positive gap. -/
def IsJumpingChampion (d x : ℕ) : Prop :=
  0 < d ∧ 0 < gapCount x d ∧ ∀ e, 0 < e → gapCount x e ≤ gapCount x d

/--
**The jumping champion conjecture** (Odlyzko–Rubinstein–Wolf, 1999).
For all sufficiently large $x$, every jumping champion for $x$ is $4$ or a primorial greater
than $1$; and $4$ and every primorial greater than $1$ are jumping champions for arbitrarily
large $x$.
-/
@[category research open, AMS 11]
theorem jumping_champion_conjecture :
    (∀ᶠ x in Filter.atTop, ∀ d, IsJumpingChampion d x → d = 4 ∨ ∃ p, p.Prime ∧ d = primorial p) ∧
    (∀ x, ∃ y, x ≤ y ∧ IsJumpingChampion 4 y) ∧
    (∀ p, p.Prime → 1 < primorial p → ∀ x, ∃ y, x ≤ y ∧ IsJumpingChampion (primorial p) y) := by
  sorry

/-- There are no gaps of size $2$ between consecutive primes up to $2$. -/
@[category test, AMS 11]
theorem gapCount_two_two : gapCount 2 2 = 0 := by
  decide

/-- The gap $1$ occurs once among consecutive primes up to $5$, namely between $2$ and $3$. -/
@[category test, AMS 11]
theorem gapCount_five_one : gapCount 5 1 = 1 := by
  decide

/-- The gap $2$ occurs twice among consecutive primes up to $7$. -/
@[category test, AMS 11]
theorem gapCount_seven_two : gapCount 7 2 = 2 := by
  decide

/-- $2$ is a jumping champion for $7$. -/
@[category test, AMS 11]
theorem isJumpingChampion_two_seven : IsJumpingChampion 2 7 := by
  refine ⟨by norm_num, by decide, fun e he => ?_⟩
  by_cases h : e < 8
  · interval_cases e <;> decide
  · have : gapCount 7 e = 0 := by
      unfold gapCount
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro ⟨p, q⟩ hpq
      simp only [Finset.mem_product, Finset.mem_range] at hpq
      rintro ⟨-, -, -, -, hd⟩
      omega
    rw [this]
    exact Nat.zero_le _

end JumpingChampion
