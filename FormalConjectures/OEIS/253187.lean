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
# Representations of $n$ as the sum of two pentagonal and a generalized decagonal number

The sequence $a(n)$ counts the number of ordered ways to write $n$ as the sum of a pentagonal
number $\frac{x(3x-1)}{2}$ ($x \ge 0$), a second pentagonal number $\frac{y(3y+1)}{2}$ ($y \ge 0$),
and a generalized decagonal number $m(4m-3)$ ($m \in \mathbb{Z}$).

*References:*
- [A253187](https://oeis.org/A253187)
-/

@[expose] public section

namespace OeisA253187

open Nat Finset

/-- Returns $1$ if $r$ is a generalized decagonal number $m(4m-3)$ for some $m \in \mathbb{Z}$
(equivalently, $16r + 9$ is a perfect square), and $0$ otherwise. -/
def countGeneralizedDecagonalIndex (r : ℕ) : ℕ :=
  if Nat.sqrt (16 * r + 9) * Nat.sqrt (16 * r + 9) = 16 * r + 9 then 1 else 0

/-- Number of ordered ways to write $n$ as the sum of a pentagonal
number, a second pentagonal number, and a generalized decagonal number. -/
def a (n : ℕ) : ℕ :=
  ∑ x ∈ range (n + 1), ∑ y ∈ range (n + 1),
    let sumPent := Nat.polygonalNumber 5 x + Nat.generalizedPolygonalNumber 5 (-(y : ℤ))
    if sumPent ≤ n then
      countGeneralizedDecagonalIndex (n - sumPent)
    else
      0

@[category test, AMS 11]
theorem a_0 : a 0 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_1 : a 1 = 2 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = 2 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 2 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = 1 := by decide +kernel

/-- The square test detects precisely the generalized decagonal numbers, including
those arising from negative indices. -/
@[category API, AMS 11]
theorem countGeneralizedDecagonalIndex_pos_iff (r : ℕ) :
    0 < countGeneralizedDecagonalIndex r ↔ ∃ z : ℤ, generalizedPolygonalNumber 10 z = r := by
  have key (z : ℤ) :
      16 * (generalizedPolygonalNumber 10 z : ℤ) + 9 = (8 * z - 3) ^ 2 := by
    change 16 * (((8 * z ^ 2 - 6 * z) / 2).toNat : ℤ) + 9 = _
    have := Int.natAbs_le_self_sq z
    rw [Int.toNat_of_nonneg (by omega),
      show (8 * z ^ 2 - 6 * z) / 2 = 4 * z ^ 2 - 3 * z by omega]
    ring
  have hite (p : Prop) [Decidable p] : (0 : ℕ) < (if p then 1 else 0) ↔ p := by
    by_cases h : p <;> simp [h]
  rw [countGeneralizedDecagonalIndex, hite]
  constructor
  · intro h
    let t := Nat.sqrt (16 * r + 9)
    have ht : t ^ 2 = 16 * r + 9 := (sq t).trans h
    have residues : ∀ i : ℕ, i < 16 → i ^ 2 % 16 = 9 → i % 8 = 3 ∨ i % 8 = 5 := by decide
    have hr := residues (t % 16) (Nat.mod_lt _ (by decide)) (by
      rw [← Nat.pow_mod, ht]
      omega)
    rw [Nat.mod_mod_of_dvd t (by decide : 8 ∣ 16)] at hr
    obtain ⟨z, hz⟩ : ∃ z : ℤ, (8 * z - 3) ^ 2 = (t : ℤ) ^ 2 := by
      rcases hr with h3 | h5
      · exact ⟨-((t : ℤ) / 8), by rw [show 8 * -((t : ℤ) / 8) - 3 = -(t : ℤ) by omega, neg_sq]⟩
      · exact ⟨(t : ℤ) / 8 + 1, by rw [show 8 * ((t : ℤ) / 8 + 1) - 3 = t by omega]⟩
    rw [← key z, show (t : ℤ) ^ 2 = 16 * (r : ℤ) + 9 by exact_mod_cast ht] at hz
    exact ⟨z, by omega⟩
  · rintro ⟨z, rfl⟩
    have hs : 16 * generalizedPolygonalNumber 10 z + 9 = (8 * z - 3).natAbs ^ 2 := by
      zify
      rw [Int.natAbs_sq, key]
    rw [hs, Nat.sqrt_eq', sq]

/-- The set of pairs $(k, m)$ appearing in Sun's universal sum conjecture. -/
def cPairs : Set (ℕ × ℕ) :=
  {(5, 7), (5, 9), (5, 13), (6, 5), (6, 7), (7, 5)}

/--
Conjecture: $a(n) > 0$ for all $n$.
- _Zhi-Wei Sun_
-/
@[category research open, AMS 11]
theorem conjecture_1 (n : ℕ) : 0 < a n := by
  sorry

/--
Conjecture: For any ordered pair $(k, m)$ among $(5,7), (5,9), (5,13), (6,5), (6,7), (7,5)$,
each nonnegative integer $n$ can be written as the sum of a $k$-gonal number, a second $k$-gonal
number, and a generalized $m$-gonal number.
- _Zhi-Wei Sun_
-/
@[category research open, AMS 11]
theorem conjecture_2 (k m : ℕ) (hkm : (k, m) ∈ cPairs) (n : ℕ) :
    ∃ x y : ℕ, ∃ z : ℤ,
      Nat.polygonalNumber k x + Nat.generalizedPolygonalNumber k (-(y : ℤ)) +
        Nat.generalizedPolygonalNumber m z = n := by
  sorry

end OeisA253187
