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
# Saturated chain partitions of LYM orders

West asks whether every LYM order has a chain partition that is $k$-saturated for every $k$.
Greene and Kleitman proved that every finite poset has a chain partition that is simultaneously
$k$-saturated and $(k+1)$-saturated. Griggs conjectured that every LYM poset has a completely
saturated chain partition. The question remains open in general. It is known for rank-symmetric
rank-unimodal LYM posets and for LYM posets of rank $2$.

*References:*
* [West](https://www.dwest.web.illinois.edu/openp/index.html), *Saturated Partitions & LYM orders*
* [GK76] Greene, C. and Kleitman, D. J. (1976). "The structure of Sperner $k$-families."
  *J. Combin. Theory Ser. A* 20, pp. 41--68.
* [Gr77] Griggs, J. R. (1977). "Sufficient conditions for a symmetric chain order."
  *SIAM J. Appl. Math.* 32, pp. 807--809.
* [Wa05] Wang, Y. (2005). "Nested chain partitions of LYM posets."
  *Discrete Appl. Math.* 145, pp. 493--497.
-/

@[expose] public section

open Finset

namespace LYMSaturatedChainPartitions

variable {α : Type*} [PartialOrder α]

/-- A rank function is the canonical grading of `α` when it is strictly monotone, increases by one
along covers, and every minimal element has rank $0$. -/
def IsGradedRank (rank : α → ℕ) : Prop :=
  StrictMono rank ∧ (∀ ⦃x y⦄, x ⋖ y → rank y = rank x + 1) ∧
    ∀ x, IsMin x → rank x = 0

/-- The number of elements of rank `r`. -/
def rankSize [Fintype α] (rank : α → ℕ) (r : ℕ) : ℕ :=
  (univ.filter fun x => rank x = r).card

/-- A finite graded poset is LYM when every antichain `A` satisfies
$\sum_{x \in A} 1/N_{r(x)} \le 1$. -/
def IsLYM [Fintype α] (rank : α → ℕ) : Prop :=
  ∀ A : Finset α, IsAntichain (· ≤ ·) (A : Set α) →
    ∑ x ∈ A, (1 : ℚ) / rankSize rank (rank x) ≤ 1

/-- A chain partition is a finite family of nonempty chains that covers each element exactly once. -/
def IsChainPartition [DecidableEq α] (𝒞 : Finset (Finset α)) : Prop :=
  (∀ C ∈ 𝒞, C.Nonempty ∧ IsChain (· ≤ ·) (C : Set α)) ∧
    ∀ x : α, ∃! C, C ∈ 𝒞 ∧ x ∈ C

/-- The largest cardinality of a union of `k` antichains. -/
noncomputable def maxUnionOfAntichains (α : Type*) [PartialOrder α] [Fintype α] (k : ℕ) : ℕ :=
  sSup { m | ∃ A : Fin k → Set α,
    (∀ i, IsAntichain (· ≤ ·) (A i)) ∧ m = (⋃ i, A i).ncard }

/-- A chain partition is `k`-saturated when $\sum_C \min(k, |C|)$ equals the largest union of
`k` antichains. -/
noncomputable def IsKSaturated [Fintype α] [DecidableEq α]
    (𝒞 : Finset (Finset α)) (k : ℕ) : Prop :=
  IsChainPartition 𝒞 ∧
    ∑ C ∈ 𝒞, min k C.card = maxUnionOfAntichains α k

@[category API, AMS 6]
lemma unionCards_nonempty [Fintype α] (k : ℕ) :
    { m | ∃ A : Fin k → Set α,
      (∀ i, IsAntichain (· ≤ ·) (A i)) ∧ m = (⋃ i, A i).ncard }.Nonempty :=
  ⟨0, fun _ => ∅, fun _ => IsAntichain.empty, by simp⟩

@[category API, AMS 6]
lemma unionCards_le_card [Fintype α] {k m : ℕ}
    (hm : ∃ A : Fin k → Set α,
      (∀ i, IsAntichain (· ≤ ·) (A i)) ∧ m = (⋃ i, A i).ncard) :
    m ≤ Fintype.card α := by
  obtain ⟨A, -, rfl⟩ := hm
  simpa [Nat.card_eq_fintype_card] using Set.ncard_le_card (⋃ i, A i)

@[category API, AMS 6]
lemma bddAbove_unionCards [Fintype α] (k : ℕ) :
    BddAbove { m | ∃ A : Fin k → Set α,
      (∀ i, IsAntichain (· ≤ ·) (A i)) ∧ m = (⋃ i, A i).ncard } :=
  ⟨Fintype.card α, fun _ hm => unionCards_le_card hm⟩

@[category API, AMS 6]
lemma le_maxUnionOfAntichains [Fintype α] {k : ℕ} {A : Fin k → Set α}
    (hA : ∀ i, IsAntichain (· ≤ ·) (A i)) :
    (⋃ i, A i).ncard ≤ maxUnionOfAntichains α k :=
  le_csSup (bddAbove_unionCards k) ⟨A, hA, rfl⟩

@[category API, AMS 6]
lemma maxUnionOfAntichains_le [Fintype α] {k n : ℕ}
    (h : ∀ A : Fin k → Set α, (∀ i, IsAntichain (· ≤ ·) (A i)) → (⋃ i, A i).ncard ≤ n) :
    maxUnionOfAntichains α k ≤ n :=
  csSup_le (unionCards_nonempty k) fun _ ⟨A, hA, hm⟩ => hm ▸ h A hA

@[category API, AMS 6]
lemma maxUnionOfAntichains_eq [Fintype α] {k n : ℕ}
    (hle : ∀ A : Fin k → Set α, (∀ i, IsAntichain (· ≤ ·) (A i)) → (⋃ i, A i).ncard ≤ n)
    (hge : ∃ A : Fin k → Set α,
      (∀ i, IsAntichain (· ≤ ·) (A i)) ∧ (⋃ i, A i).ncard = n) :
    maxUnionOfAntichains α k = n :=
  le_antisymm (maxUnionOfAntichains_le hle) <| by
    obtain ⟨A, hA, hcard⟩ := hge
    exact hcard ▸ le_maxUnionOfAntichains hA

omit [PartialOrder α] in
@[category API, AMS 6]
lemma ncard_iUnion_le_sum [Finite α] :
    ∀ {k : ℕ} (A : Fin k → Set α), (⋃ i, A i).ncard ≤ ∑ i, (A i).ncard
  | 0, _ => by simp
  | k + 1, A => by
    have hsplit : (⋃ i : Fin (k + 1), A i) = A 0 ∪ ⋃ i : Fin k, A i.succ := by
      ext x
      constructor
      · intro hx
        obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hx
        cases i using Fin.cases with
        | zero => exact Or.inl hi
        | succ i => exact Or.inr (Set.mem_iUnion.2 ⟨i, hi⟩)
      · intro hx
        rcases hx with hx | hx
        · exact Set.mem_iUnion.2 ⟨0, hx⟩
        · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hx
          exact Set.mem_iUnion.2 ⟨i.succ, hi⟩
    rw [hsplit, Fin.sum_univ_succ]
    exact (Set.ncard_union_le _ _).trans
      (Nat.add_le_add_left (ncard_iUnion_le_sum fun i => A i.succ) _)

@[category API, AMS 6]
lemma isAntichain_of_subsingleton {s : Set α} (hs : s.Subsingleton) :
    IsAntichain (· ≤ ·) s :=
  fun _ ha _ hb hne _ => hne (hs ha hb)

@[category API, AMS 6]
lemma fin_val_covBy {n : ℕ} {x y : Fin n} (h : x ⋖ y) : (y : ℕ) = x + 1 := by
  rw [Fin.covBy_iff, Nat.covBy_iff_add_one_eq] at h
  exact h.symm

@[category API, AMS 6]
lemma rankSize_fin_val {n : ℕ} (x : Fin n) :
    rankSize (fun y : Fin n => (y : ℕ)) x = 1 := by
  simp only [rankSize]
  refine card_eq_one.2 ⟨x, ?_⟩
  ext y
  simp [Fin.ext_iff]

@[category API, AMS 6]
lemma antichain_fin_ncard_le_one {n : ℕ} {A : Set (Fin n)}
    (hA : IsAntichain (· ≤ ·) A) : A.ncard ≤ 1 := by
  rw [Set.ncard_le_one]
  intro x hx y hy
  rcases le_total x y with hxy | hyx
  · exact hA.eq hx hy hxy
  · exact (hA.eq hy hx hyx).symm

/-- The union of no antichains is empty, so its maximum size is $0$. -/
@[category API, AMS 6]
theorem maxUnionOfAntichains_zero [Fintype α] : maxUnionOfAntichains α 0 = 0 := by
  apply le_antisymm
  · refine maxUnionOfAntichains_le fun A _ => ?_
    simp
  · exact Nat.zero_le _

/-- The usual order on `Fin n` is graded by the underlying natural number. -/
@[category API, AMS 6]
theorem isGradedRank_fin_val (n : ℕ) : IsGradedRank (fun x : Fin n => (x : ℕ)) := by
  refine ⟨Fin.val_strictMono, fun _ _ h => fin_val_covBy h, ?_⟩
  intro x hx
  by_contra hne
  have hpos : 0 < (x : ℕ) := Nat.pos_of_ne_zero hne
  let y : Fin n := ⟨(x : ℕ) - 1, (Nat.sub_lt hpos (by decide)).trans x.2⟩
  have hy : y < x := Nat.sub_lt hpos (by decide)
  exact (not_le_of_gt hy) (hx hy.le)

/-- A finite chain, ranked by position, satisfies the LYM inequality. -/
@[category API, AMS 6]
theorem isLYM_fin_val (n : ℕ) : IsLYM (fun x : Fin n => (x : ℕ)) := by
  intro A hA
  have hcard : A.card ≤ 1 := by
    simpa using antichain_fin_ncard_le_one (A := (A : Set (Fin n))) hA
  have hsub : ∀ x ∈ A, ∀ y ∈ A, x = y := card_le_one.1 hcard
  by_cases hA0 : A = ∅
  · simp [hA0]
  · obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.2 hA0
    have hAx : A = {x} := eq_singleton_iff_unique_mem.2 ⟨hx, fun y hy => hsub y hy x hx⟩
    simp [hAx, rankSize_fin_val]

/-- The whole of a nonempty finite chain is a chain partition with one block. -/
@[category API, AMS 6]
theorem isChainPartition_univ_fin (n : ℕ) :
    IsChainPartition ({(univ : Finset (Fin (n + 1)))} : Finset (Finset (Fin (n + 1)))) := by
  constructor
  · intro C hC
    simp only [mem_singleton] at hC
    subst hC
    exact ⟨univ_nonempty, fun x _ y _ _ => le_total x y⟩
  · intro x
    refine ⟨univ, ⟨mem_singleton_self _, mem_univ x⟩, ?_⟩
    intro C hC
    exact mem_singleton.1 hC.1

def chainAntichainFamily (n k : ℕ) (i : Fin k) : Set (Fin n) :=
  if h : (i : ℕ) < n then {⟨i, h⟩} else ∅

@[category API, AMS 6]
lemma isAntichain_chainAntichainFamily (n k : ℕ) (i : Fin k) :
    IsAntichain (· ≤ ·) (chainAntichainFamily n k i) := by
  unfold chainAntichainFamily
  split_ifs
  · exact isAntichain_of_subsingleton Set.subsingleton_singleton
  · exact IsAntichain.empty

@[category API, AMS 6]
lemma mem_iUnion_chainAntichainFamily {n k : ℕ} {x : Fin n} :
    x ∈ ⋃ i, chainAntichainFamily n k i ↔ (x : ℕ) < k := by
  constructor
  · intro hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hx
    unfold chainAntichainFamily at hi
    split_ifs at hi with h
    · simp only [Set.mem_singleton_iff] at hi
      subst hi
      exact i.2
    · simp at hi
  · intro hx
    refine Set.mem_iUnion.2 ⟨⟨x, hx⟩, ?_⟩
    simp [chainAntichainFamily, x.2]

@[category API, AMS 6]
lemma ncard_iUnion_chainAntichainFamily (n k : ℕ) :
    (⋃ i, chainAntichainFamily n k i).ncard = min k n := by
  have hset : (⋃ i, chainAntichainFamily n k i) = { x : Fin n | (x : ℕ) < k } := by
    ext x
    exact mem_iUnion_chainAntichainFamily
  rw [hset]
  have hcard : ({ x : Fin n | (x : ℕ) < k } : Set (Fin n)).ncard =
      (univ.filter fun x : Fin n => (x : ℕ) < k).card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext x
    simp
  rw [hcard, ← Fintype.card_subtype (fun x : Fin n => (x : ℕ) < k)]
  let e : { x : Fin n // (x : ℕ) < k } ≃ Fin (min k n) :=
    { toFun := fun x => ⟨x.1, lt_min x.2 x.1.2⟩
      invFun := fun i =>
        ⟨⟨i, lt_of_lt_of_le i.2 (min_le_right k n)⟩, lt_of_lt_of_le i.2 (min_le_left k n)⟩
      left_inv := fun _ => Subtype.ext (Fin.ext rfl)
      right_inv := fun _ => Fin.ext rfl }
  rw [Fintype.card_congr e, Fintype.card_fin]

@[category API, AMS 6]
lemma maxUnionOfAntichains_fin (n k : ℕ) :
    maxUnionOfAntichains (Fin n) k = min k n := by
  refine maxUnionOfAntichains_eq ?_ ⟨chainAntichainFamily n k, isAntichain_chainAntichainFamily n k,
    ncard_iUnion_chainAntichainFamily n k⟩
  intro A hA
  have hle_k : (⋃ i, A i).ncard ≤ k := by
    refine (ncard_iUnion_le_sum A).trans ?_
    calc
      ∑ i, (A i).ncard ≤ ∑ _i : Fin k, 1 :=
        sum_le_sum fun i _ => antichain_fin_ncard_le_one (hA i)
      _ = k := by simp
  have hle_n : (⋃ i, A i).ncard ≤ n := by
    simpa [Nat.card_eq_fintype_card, Fintype.card_fin] using
      Set.ncard_le_card (⋃ i, A i)
  exact le_min hle_k hle_n

/-- The one-block partition of a nonempty finite chain is `k`-saturated for every `k`. -/
@[category API, AMS 6]
theorem isKSaturated_univ_fin (n k : ℕ) :
    IsKSaturated ({(univ : Finset (Fin (n + 1)))} : Finset (Finset (Fin (n + 1)))) k := by
  refine ⟨isChainPartition_univ_fin n, ?_⟩
  simp [maxUnionOfAntichains_fin, Fintype.card_fin]

/--
Does every finite graded LYM poset have a chain partition that is $k$-saturated for every $k$?
-/
@[category research open, question, AMS 6]
theorem lym_saturated_chain_partitions :
    ∀ {α : Type} [Fintype α] [PartialOrder α] [DecidableEq α] (rank : α → ℕ),
      IsGradedRank rank → IsLYM rank →
        ∃ 𝒞 : Finset (Finset α), ∀ k : ℕ, IsKSaturated 𝒞 k := by
  sorry

end LYMSaturatedChainPartitions
