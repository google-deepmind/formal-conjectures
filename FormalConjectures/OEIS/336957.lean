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
# The Enots Wolley sequence

This is the lexicographically earliest infinite sequence of distinct positive integers in which
each term after the first two shares a prime factor with the preceding term and is coprime to
the term two places back. It begins with $1,2,6,15,35,14$. We study the order of terms of
the form $2p$ for odd primes $p$.

*References:*
- [A336957](https://oeis.org/A336957)
- [Official initial terms](https://oeis.org/A336957/b336957.txt)
- [A337275](https://oeis.org/A337275) and [A338074](https://oeis.org/A338074)
-/

@[expose] public section

namespace OeisA336957

/-- The last term has a prime factor available to share with its successor. -/
structure State where
  used : Finset ℕ
  older : ℕ
  current : ℕ
  older_pos : 0 < older
  current_pos : 0 < current
  older_mem : older ∈ used
  current_mem : current ∈ used
  available : ∃ p ∈ current.primeFactors, ¬ (p ∣ older)

/-- OEIS Theorem 1 requires a prime absent from the previous term to allow continuation. -/
def Admissible (s : State) (m : ℕ) : Prop :=
  0 < m ∧ m ∉ s.used ∧ ¬Nat.Coprime m s.current ∧ Nat.Coprime m s.older ∧
    ∃ p ∈ m.primeFactors, ¬ (p ∣ s.current)

instance (s : State) (m : ℕ) : Decidable (Admissible s m) :=
  inferInstanceAs (Decidable (0 < m ∧ m ∉ s.used ∧ ¬Nat.Coprime m s.current ∧
    Nat.Coprime m s.older ∧ ∃ p ∈ m.primeFactors, ¬ (p ∣ s.current)))

/-- Search in increasing order up to the bound supplied by Bertrand's postulate. -/
def search (s : State) : Option ℕ :=
  (List.range' 0 (s.current * (2 * (s.used.sup id + 1)) + 1)).find?
    (fun m => decide (Admissible s m))

/-- An available factor times a prime larger than every used term lies in the search range. -/
@[category API, AMS 11]
theorem search_is_some (s : State) : (search s).isSome := by
  obtain ⟨r, hr, hro⟩ := s.available
  obtain ⟨p, hp, hgt, hle⟩ :=
    Nat.exists_prime_lt_and_le_two_mul (s.used.sup id + 1) (by omega)
  have hcur : s.current ≤ s.used.sup id := Finset.le_sup (f := id) s.current_mem
  have hold : s.older ≤ s.used.sup id := Finset.le_sup (f := id) s.older_mem
  have hrp := Nat.prime_of_mem_primeFactors hr
  have hpos := Nat.mul_pos hrp.pos hp.pos
  have hlarge : p ≤ r * p := Nat.le_of_dvd hpos (dvd_mul_left p r)
  have hfresh : r * p ∉ s.used := by
    intro h
    have : r * p ≤ s.used.sup id := Finset.le_sup (f := id) h
    omega
  have hcop : Nat.Coprime p s.older :=
    hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt s.older_pos (by omega))
  unfold search
  refine List.find?_isSome.mpr ⟨r * p, List.mem_range'_1.mpr ⟨Nat.zero_le _, ?_⟩, ?_⟩
  · have := Nat.mul_le_mul (Nat.le_of_mem_primeFactors hr) hle
    omega
  · apply decide_eq_true
    refine ⟨hpos, hfresh, ?_, (hrp.coprime_iff_not_dvd.mpr hro).mul_left hcop, p, ?_, ?_⟩
    · exact Nat.not_coprime_of_dvd_of_dvd hrp.one_lt (dvd_mul_right r p)
        (Nat.dvd_of_mem_primeFactors hr)
    · exact hp.mem_primeFactors (dvd_mul_left p r) hpos.ne'
    · exact Nat.not_dvd_of_pos_of_lt s.current_pos (by omega)

/-- The least admissible next term. -/
def next (s : State) : ℕ := (search s).get (search_is_some s)

/-- The first match is minimal even among candidates outside the search range. -/
@[category API, AMS 11]
theorem next_spec (s : State) :
    Admissible s (next s) ∧ ∀ m, Admissible s m → next s ≤ m := by
  have hs : search s = some (next s) := (Option.some_get (search_is_some s)).symm
  unfold search at hs
  obtain ⟨h, _, hmin⟩ := List.find?_range'_eq_some.mp hs
  refine ⟨of_decide_eq_true h, fun m hm => le_of_not_gt fun hlt => ?_⟩
  have := hmin m (Nat.zero_le m) hlt
  simp [hm] at this

/-- Append the least admissible term and retain its available prime factor. -/
def step (s : State) : State where
  used := insert (next s) s.used
  older := s.current
  current := next s
  older_pos := s.current_pos
  current_pos := (next_spec s).1.1
  older_mem := Finset.mem_insert_of_mem s.current_mem
  current_mem := Finset.mem_insert_self _ _
  available := (next_spec s).1.2.2.2.2

/-- The state after $n+2$ terms. -/
def state : ℕ → State
  | 0 => ⟨{1, 2}, 1, 2, by decide, by decide, by decide, by decide, by decide +kernel⟩
  | n + 1 => step (state n)

/-- The one-based Enots Wolley sequence, extended by $a(0)=0$. -/
def a : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => (state n).current

@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by rfl

@[category test, AMS 11]
theorem a_2 : a 2 = 2 := by rfl

@[category test, AMS 11]
theorem a_3 : a 3 = 6 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = 15 := by decide +kernel

@[category test, AMS 11]
theorem a_5 : a 5 = 35 := by decide +kernel

@[category test, AMS 11]
theorem a_6 : a 6 = 14 := by decide +kernel

@[category test, AMS 11]
theorem a_0 : a 0 = 0 := by rfl

/-- The choice $4$ would leave no prime available for the fourth term. -/
@[category test, AMS 11]
theorem four_blocks_continuation : ¬Admissible (state 0) 4 := by decide +kernel

/-- The smaller prime comes first in each pair, so the last block gives two inversions. -/
def exceptions : Finset (ℕ × ℕ) := {(5, 7), (29, 31), (107, 109), (107, 113)}

@[category test, AMS 11]
theorem last_block :
    (107, 109) ∈ exceptions ∧ (107, 113) ∈ exceptions ∧ (109, 113) ∉ exceptions := by
  decide

/-- N. J. A. Sloane's order conjecture in [A336957](https://oeis.org/A336957), October 21, 2020.

"The differences between the two sequences are caused by the fact that although normally if p
and q are odd primes with p < q, then 2p precedes 2q, this is not true for the following primes:
(7,5), (31,29), and (109, 113, 107), which appear in the order shown. We conjecture that these
are the only exceptions." -/
@[category research open, AMS 11]
theorem twice_prime_inversions (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hop : Odd p) (hoq : Odd q) (hpq : p < q) :
    (∃ i j : ℕ, 0 < i ∧ i < j ∧ a i = 2 * q ∧ a j = 2 * p) ↔ (p, q) ∈ exceptions := by
  sorry

end OeisA336957
