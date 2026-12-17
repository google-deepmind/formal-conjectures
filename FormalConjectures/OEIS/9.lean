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
# Partitions into distinct parts

The strict partition number $q(n)$ counts partitions of $n$ into distinct positive integers.
For instance, $q(4)=2$ from the partitions $4$ and $3+1$. The unrestricted count $p(n)$
also allows repeated parts.

*References:*
- [A000009](https://oeis.org/A000009)
- [A000041](https://oeis.org/A000041)
-/

@[expose] public section

namespace OeisA9

/-- The number of partitions of $n$ with no repeated part. -/
def a (n : ℕ) : ℕ := (Nat.Partition.distincts n).card

/-- Strict partitions correspond to subsets of $\{1,\ldots,n\}$ with sum $n$. -/
@[category API, AMS 5 11]
theorem a_eq_card_subsets (n : ℕ) :
    a n = ((Finset.Icc 1 n).powerset.filter fun s => s.val.sum = n).card := by
  unfold a Nat.Partition.distincts
  refine Finset.card_bij (fun p hp => ⟨p.parts, (Finset.mem_filter.mp hp).2⟩) ?_ ?_ ?_
  · intro p hp
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, p.parts_sum⟩
    intro i hi
    have hmem : i ∈ p.parts := hi
    exact Finset.mem_Icc.mpr ⟨p.parts_pos hmem, Nat.Partition.le_of_mem_parts hmem⟩
  · intro p hp q hq h
    exact Nat.Partition.ext (congrArg Finset.val h)
  · intro s hs
    obtain ⟨hsub, hsum⟩ := Finset.mem_filter.mp hs
    have hpos : ∀ {i}, i ∈ s.val → 0 < i :=
      fun hi => (Finset.mem_Icc.mp (Finset.mem_powerset.mp hsub hi)).1
    exact ⟨⟨s.val, hpos, hsum⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.nodup⟩, rfl⟩

@[category test, AMS 5 11]
theorem a_0 : a 0 = 1 := by rw [a_eq_card_subsets]; decide +kernel

@[category test, AMS 5 11]
theorem a_1 : a 1 = 1 := by rw [a_eq_card_subsets]; decide +kernel

@[category test, AMS 5 11]
theorem a_2 : a 2 = 1 := by rw [a_eq_card_subsets]; decide +kernel

@[category test, AMS 5 11]
theorem a_3 : a 3 = 2 := by rw [a_eq_card_subsets]; decide +kernel

@[category test, AMS 5 11]
theorem a_4 : a 4 = 2 := by rw [a_eq_card_subsets]; decide +kernel

@[category test, AMS 5 11]
theorem a_5 : a 5 = 3 := by rw [a_eq_card_subsets]; decide +kernel

@[category test, AMS 5 11]
theorem a_6 : a 6 = 4 := by rw [a_eq_card_subsets]; decide +kernel

@[category test, AMS 5 11]
theorem a_7 : a 7 = 5 := by rw [a_eq_card_subsets]; decide +kernel

@[category test, AMS 5 11]
theorem a_8 : a 8 = 6 := by rw [a_eq_card_subsets]; decide +kernel

/-- Every integer has a partition, so subtracting one from $p(n)$ is exact. -/
@[category API, AMS 5 11]
theorem partition_number_pos (n : ℕ) : 0 < Nat.partitionNumber n :=
  Fintype.card_pos (α := Nat.Partition n)

/-- The strict partition count at $7$ divides $15$. -/
@[category test, AMS 5 11]
theorem divides_at_seven : a 7 ∣ 15 := by
  rw [a_7]
  decide

/-- At $8$ the three divisibility tests all fail. -/
@[category test, AMS 5 11]
theorem nondivisibility_at_eight : ¬ a 8 ∣ 22 ∧ ¬ a 8 ∣ 21 ∧ ¬ a 8 ∣ 23 := by
  rw [a_8]
  decide

/--
"Conjecture: For each integer n > 7, a(n) divides none of p(n), p(n) - 1 and p(n) + 1,
where p(n) is the number of partitions of n given by A000041."
-/
@[category research open, AMS 5 11]
theorem strict_partition_nondivisibility : ∀ n : ℕ, 7 < n →
    ¬ a n ∣ Nat.partitionNumber n ∧ ¬ a n ∣ Nat.partitionNumber n - 1 ∧
      ¬ a n ∣ Nat.partitionNumber n + 1 := by
  sorry

end OeisA9
