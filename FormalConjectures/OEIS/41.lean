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
# No powers as partition numbers

There are no partition numbers $a(k)$ of the form $x^m$, with $x,m$ integers $>1$.

*Reference:* [A000041](https://oeis.org/A000041)
-/

@[expose] public section

namespace OeisA41

open Nat Finset

/-- Enumerate partitions of $n$ with at most $l$ parts by adjoining a positive first part.
The finite set removes repeated choices of the same multiset. -/
def parts : ℕ → ℕ → Finset (Multiset ℕ)
  | 0, n => if n = 0 then {0} else ∅
  | l + 1, n => if n = 0 then {0} else
      (range n).biUnion fun i ↦ (parts l i).image fun s ↦ (n - i) ::ₘ s

/-- Forgetting the proof fields identifies partitions with the enumerated multisets. -/
@[category API, AMS 11]
theorem card_parts (k : ℕ) : partitionNumber k = (parts k k).card := by
  have zero (s : Multiset ℕ) : s = 0 ↔ (∀ i ∈ s, 0 < i) ∧ s.sum = 0 := by
    refine ⟨by rintro rfl; simp, ?_⟩
    rintro ⟨h, hsum⟩
    exact Partition.partition_zero_parts ⟨s, fun {_} hi ↦ h _ hi, hsum⟩
  have mem (l n : ℕ) (hn : n ≤ l) (s : Multiset ℕ) :
      s ∈ parts l n ↔ (∀ i ∈ s, 0 < i) ∧ s.sum = n := by
    induction l generalizing n s with
    | zero =>
      rw [show n = 0 by omega, parts, if_pos rfl, mem_singleton, zero s]
    | succ l ih =>
      rw [parts]
      split
      · subst n
        rw [mem_singleton, zero s]
      · simp only [mem_biUnion, mem_range, mem_image]
        constructor
        · rintro ⟨i, hi, t, ht, rfl⟩
          obtain ⟨h₁, h₂⟩ := (ih i (by omega) t).mp ht
          simpa [h₂, Nat.sub_add_cancel hi.le, hi] using h₁
        · rintro ⟨h₁, h₂⟩
          induction s using Multiset.induction_on with
          | empty => simp at h₂; omega
          | cons a t _ =>
            rw [Multiset.sum_cons] at h₂
            have ha := h₁ a (by simp)
            exact ⟨t.sum, by omega, t, (ih t.sum (by omega) t).mpr
              ⟨fun i hi ↦ h₁ i (Multiset.mem_cons_of_mem hi), rfl⟩,
              by rw [show n - t.sum = a by omega]⟩
  rw [partitionNumber, Fintype.card]
  apply Finset.card_bij (fun (p : Partition k) _ ↦ p.parts)
  · exact fun p _ ↦ (mem k k le_rfl _).mpr ⟨fun _ hi ↦ p.parts_pos hi, p.parts_sum⟩
  · exact fun p _ q _ h ↦ Nat.Partition.ext h
  · intro s hs
    obtain ⟨hp, hsum⟩ := (mem k k le_rfl s).mp hs
    exact ⟨⟨s, fun {_} hi ↦ hp _ hi, hsum⟩, mem_univ _, rfl⟩

@[category test, AMS 11]
theorem partitionNumber_3 : partitionNumber 3 = 3 := by
  rw [card_parts]
  decide +kernel

@[category test, AMS 11]
theorem partitionNumber_4 : partitionNumber 4 = 5 := by
  rw [card_parts]
  decide +kernel

@[category test, AMS 11]
theorem partitionNumber_5 : partitionNumber 5 = 7 := by
  rw [card_parts]
  decide +kernel

/-- At index $k$ it suffices to rule out prime exponents below $k$. Forgetting the
order of a composition gives the bound $p(k) \le 2^{k-1}$. -/
@[category API, AMS 11]
theorem no_power_iff_prime_exponents (k : ℕ) :
    ¬ IsPerfectPower (partitionNumber k) ↔
      ∀ x p : ℕ, 1 < x → p.Prime → p < k → x ^ p ≠ partitionNumber k := by
  constructor
  · exact fun h x p hx hp _ he ↦ h ⟨x, p, hx, hp.one_lt, he⟩
  · rintro h ⟨x, m, hx, hm, he⟩
    have hb : 2 ^ m ≤ (2 : ℕ) ^ (k - 1) := by
      rw [← composition_card]
      refine (Nat.pow_le_pow_left hx m).trans ?_
      rw [he]
      exact Fintype.card_le_of_surjective _ Partition.ofComposition_surj
    have hm' := (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp hb
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
    have hp' := Nat.le_of_dvd (by omega : 0 < m) hd
    obtain ⟨q, rfl⟩ := hd
    apply h (x ^ q) p (Nat.one_lt_pow (by rintro rfl; simp at hm) hx) hp (by omega)
    rwa [← pow_mul, mul_comm q]

/-- Sun's assertion for the first six partition numbers. -/
@[category test, AMS 11]
theorem no_power_of_le_five (k : ℕ) (hk : k ≤ 5) : ¬ IsPerfectPower (partitionNumber k) := by
  interval_cases k <;>
    simp only [partitionNumber_zero, partitionNumber_one, partitionNumber_two,
      partitionNumber_3, partitionNumber_4, partitionNumber_5] <;> decide +kernel

/--
There are no partition numbers $a(k)$ of the form $x^m$, with $x,m$ integers $>1$.
See comment by Zhi-Wei Sun (Dec 02 2013).
-/
@[category research open, question, AMS 11]
theorem noPowerPartitionNumber : ∀ k, ¬IsPerfectPower (partitionNumber k) := by
  sorry

end OeisA41
