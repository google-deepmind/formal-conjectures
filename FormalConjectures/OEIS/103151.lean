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
public import FormalConjectures.Wikipedia.GoldbachConjecture

/-!
# Number of decompositions of $2n+1$ into $2p+q$, where $p$ and $q$ are both odd primes

*References:*
- [A103151](https://oeis.org/A103151)
-/

@[expose] public section

namespace OeisA103151

/--
The primary defining sequence `a`.
`a n` is the number of decompositions of `2n+1` into `2p+q`, where `p` and `q` are both odd primes.
-/
def a (n : ℕ) : ℕ :=
  -- We count the number of odd primes $p$ that satisfy the constraints.
  -- The range $p \le n$ is sufficient, as larger $p$ would make $q \le 1$, which is not prime.
  Finset.card (Finset.filter (fun p : ℕ =>
    -- p must be an odd prime.
    p.Prime ∧
    p ≠ 2 ∧
    -- Ensure the expression for $q$ is positive, so Nat subtraction is well-defined for prime $q$.
    2 * p < 2 * n + 1 ∧
    -- q = 2n+1 - 2p must be prime (and is automatically odd).
    Nat.Prime (2 * n + 1 - 2 * p)
  ) (Finset.range (n + 1)))

/-- Term theorems verifying the first few values of the sequence against the official OEIS b-file -/
@[category test, AMS 11]
theorem a_1 : a 1 = 0 := by decide

@[category test, AMS 11]
theorem a_2 : a 2 = 0 := by decide

@[category test, AMS 11]
theorem a_3 : a 3 = 0 := by decide

@[category test, AMS 11]
theorem a_4 : a 4 = 1 := by decide

@[category test, AMS 11]
theorem a_5 : a 5 = 1 := by decide

/-- A positive count is equivalent to a representation by two odd primes, one repeated. -/
@[category API, AMS 11]
lemma a_pos_iff (n : ℕ) :
    0 < a n ↔ ∃ p q : ℕ, p.Prime ∧ Odd p ∧ q.Prime ∧ Odd q ∧ 2 * n + 1 = 2 * p + q := by
  rw [a, Finset.card_pos]
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨_, hp, hne, hlt, hq⟩ := Finset.mem_filter.mp hp
    exact ⟨p, _, hp, hp.odd_of_ne_two hne, hq, ⟨n - p, by omega⟩, by omega⟩
  · rintro ⟨p, q, hp, hop, hq, _, he⟩
    have := hq.two_le
    refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp, ?_, by omega, ?_⟩⟩
    · exact fun h => (by decide : ¬ Odd (2 : ℕ)) (h ▸ hop)
    · rwa [show 2 * n + 1 - 2 * p = q by omega]

/-- The conjecture implies weak Goldbach. The first odd input above $5$ is
$7 = 2 + 2 + 3$, where the repeated prime is even. -/
@[category test, AMS 11]
theorem atMostThreePrimes_of_a_pos (h : ∀ n : ℕ, n ≥ 4 → a n ≥ 1)
    (n : ℕ) (hodd : Odd n) (hn : 1 < n) :
    ∃ s : Multiset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, Nat.Prime p) ∧ s.sum = n := by
  refine TernaryGoldbachConjecture.atMostThreePrimes_of_ternaryGoldbach ?_ n hn hodd
  rintro _ hm ⟨k, rfl⟩
  by_cases hk : k ≥ 4
  · obtain ⟨p, q, hp, _, hq, _, he⟩ := (a_pos_iff k).mp (h k hk)
    exact ⟨p, p, q, hp, hp, hq, by omega⟩
  · exact ⟨2, 2, 3, by decide, by decide, by decide, by omega⟩

/--
Conjecture: all items for $n \ge 4$ are greater than or equal to $1$. This is a stronger
conjecture than the Goldbach conjecture.
-/
@[category research open, AMS 11]
theorem conjecture (n : ℕ) (hn : n ≥ 4) : a n ≥ 1 := by
  sorry

end OeisA103151
