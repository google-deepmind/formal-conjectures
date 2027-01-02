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
# The removable pair conjecture

*References:*
* [Tr75] W. T. Trotter, *Inequalities in dimension theory for posets*,
  Proc. Amer. Math. Soc. 47 (1975), 311–316.
* [Tr92] W. T. Trotter, *Combinatorics and partially ordered sets: Dimension theory*,
  Johns Hopkins University Press, 1992.
* [We] D. West, *Removable Pair Conjecture (1971)*,
  https://www.dwest.web.illinois.edu/openp/rempair.html
* [BHP14] C. Biró, P. Hamburger and A. Pór,
  *The proof of the removable pair conjecture for fractional dimension*,
  Electron. J. Combin. 21 (2014), P1.63.

The order dimension of a poset is the least number of linear extensions whose
intersection is the poset. Trotter conjectured that every finite poset with at
least three elements has two distinct elements whose removal decreases the
dimension by at most one. The analogous statement for fractional dimension is
a theorem [BHP14]. The statement for ordinary order dimension remains open.
-/

@[expose] public section

namespace RemovablePairConjecture

variable {α : Type*}

/-- A linear extension of a partial order `P` is a linear order that contains `P`. -/
def IsLinearExtension (P L : α → α → Prop) : Prop :=
  IsPartialOrder α P ∧ IsLinearOrder α L ∧ ∀ x y, P x y → L x y

/-- A family of linear extensions realizes `P` when `x` is below `y` in `P` if and
only if `x` is below `y` in every extension of the family. -/
def IsRealizer [PartialOrder α] {d : ℕ} (L : Fin d → α → α → Prop) : Prop :=
  (∀ i, IsLinearExtension (· ≤ ·) (L i)) ∧ ∀ x y, x ≤ y ↔ ∀ i, L i x y

/-- The order dimension is the least positive number of linear extensions whose
intersection is the poset. The empty family is excluded: its vacuous intersection
would give a singleton dimension `0`, while a nonempty chain has dimension `1`. -/
noncomputable def orderDim (α : Type*) [PartialOrder α] : ℕ :=
  sInf {d : ℕ | 0 < d ∧ ∃ L : Fin d → α → α → Prop, IsRealizer L}

/-- The relation that forces `y` below `x` and keeps every comparison already in the
poset. When `x ≰ y`, this is a partial order. -/
def forceBelow [LE α] (x y a b : α) : Prop :=
  a ≤ b ∨ a ≤ y ∧ x ≤ b

/-- The poset obtained by deleting two elements, with the induced order. -/
abbrev DeletePair (α : Type*) (x y : α) :=
  {z : α // z ≠ x ∧ z ≠ y}

/-- A pair is removable when the two elements are distinct and deleting them
decreases the order dimension by at most one. -/
def IsRemovablePair [PartialOrder α] (x y : α) : Prop :=
  x ≠ y ∧ orderDim α ≤ orderDim (DeletePair α x y) + 1

/--
**The removable pair conjecture (Trotter, 1971).**

Every finite poset with at least three elements has two distinct elements whose
removal decreases the order dimension by at most one.

*References:* [Tr75], [Tr92], [We].
-/
@[category research open, AMS 6]
theorem removable_pair_conjecture :
    ∀ (α : Type) [Fintype α] [PartialOrder α],
      3 ≤ Fintype.card α → ∃ x y : α, IsRemovablePair x y := by
  sorry

/-- A linear order is a linear extension of itself. -/
@[category API, AMS 6]
theorem isLinearExtension_self [PartialOrder α] [IsLinearOrder α (· ≤ ·)] :
    IsLinearExtension (α := α) (· ≤ ·) (· ≤ ·) :=
  ⟨inferInstance, inferInstance, fun _ _ h => h⟩

/-- Forcing `y` below `x` yields a partial order whenever `x` is not already below `y`. -/
@[category API, AMS 6]
theorem isPartialOrder_forceBelow [PartialOrder α] {x y : α} (hxy : ¬ x ≤ y) :
    IsPartialOrder α (forceBelow x y) where
  refl a := Or.inl le_rfl
  trans a b c hab hbc := by
    rcases hab with hab | ⟨hay, hxb⟩
    · rcases hbc with hbc | ⟨hby, hxc⟩
      · exact Or.inl (hab.trans hbc)
      · exact Or.inr ⟨hab.trans hby, hxc⟩
    · rcases hbc with hbc | ⟨hby, hxc⟩
      · exact Or.inr ⟨hay, hxb.trans hbc⟩
      · exact (hxy (hxb.trans hby)).elim
  antisymm a b hab hba := by
    rcases hab with hab | ⟨hay, hxb⟩
    · rcases hba with hba | ⟨hby, hxa⟩
      · exact le_antisymm hab hba
      · exact (hxy (hxa.trans (hab.trans hby))).elim
    · rcases hba with hba | ⟨hby, _hxa⟩
      · exact (hxy (hxb.trans (hba.trans hay))).elim
      · exact (hxy (hxb.trans hby)).elim

/-- If `x` is not below `y`, some linear extension places `y` strictly below `x`. -/
@[category API, AMS 6]
theorem exists_linearExtension_rev [PartialOrder α] {x y : α} (hxy : ¬ x ≤ y) :
    ∃ L : α → α → Prop, IsLinearExtension (· ≤ ·) L ∧ L y x ∧ ¬ L x y := by
  have := isPartialOrder_forceBelow hxy
  obtain ⟨L, hL, hforce⟩ := extend_partialOrder (forceBelow x y)
  have hyx : L y x := hforce y x (Or.inr ⟨le_rfl, le_rfl⟩)
  refine ⟨L, ⟨inferInstance, hL, fun a b hab => hforce a b (Or.inl hab)⟩, hyx, ?_⟩
  intro hxyL
  have : x = y := hL.antisymm x y hxyL hyx
  exact hxy (this ▸ le_rfl)

/-- Every poset has a linear extension. -/
@[category API, AMS 6]
theorem exists_linearExtension [PartialOrder α] :
    ∃ L : α → α → Prop, IsLinearExtension (· ≤ ·) L := by
  obtain ⟨L, hL, hle⟩ := extend_partialOrder ((· ≤ ·) : α → α → Prop)
  exact ⟨L, inferInstance, hL, fun x y h => hle x y h⟩

/-- A chosen linear extension that reverses a pair `x ≰ y`. -/
@[category API, AMS 6]
noncomputable def reverseExtension [PartialOrder α] {x y : α} (hxy : ¬ x ≤ y) :
    α → α → Prop :=
  (exists_linearExtension_rev hxy).choose

@[category API, AMS 6]
lemma reverseExtension_spec [PartialOrder α] {x y : α} (hxy : ¬ x ≤ y) :
    IsLinearExtension (· ≤ ·) (reverseExtension hxy) ∧
      reverseExtension hxy y x ∧ ¬ reverseExtension hxy x y :=
  (exists_linearExtension_rev hxy).choose_spec

@[category API, AMS 6]
lemma not_le_of_mem_bad [Fintype α] [PartialOrder α] [DecidableEq α] [DecidableLE α]
    {p : α × α}
    (hp : p ∈ Finset.univ.filter fun q : α × α => ¬ q.1 ≤ q.2) : ¬ p.1 ≤ p.2 :=
  (Finset.mem_filter.mp hp).2

/-- A linear extension reversing `p`, or a dummy relation if `p` is already comparable. -/
@[category API, AMS 6]
noncomputable def reversePair [PartialOrder α] [DecidableLE α] (p : α × α) : α → α → Prop :=
  if h : ¬ p.1 ≤ p.2 then reverseExtension h else fun _ _ => True

@[category API, AMS 6]
lemma reversePair_spec [PartialOrder α] [DecidableLE α] {p : α × α} (hp : ¬ p.1 ≤ p.2) :
    IsLinearExtension (· ≤ ·) (reversePair p) ∧ reversePair p p.2 p.1 ∧ ¬ reversePair p p.1 p.2 := by
  simpa [reversePair, hp] using reverseExtension_spec hp

/-- Every finite poset has a realizer. -/
@[category API, AMS 6]
theorem exists_isRealizer [Fintype α] [PartialOrder α] [DecidableEq α] [DecidableLE α] :
    ∃ d, 0 < d ∧ ∃ L, IsRealizer (α := α) (d := d) L := by
  obtain ⟨L0, hL0⟩ := exists_linearExtension (α := α)
  let bad : Finset (α × α) := Finset.univ.filter fun p => ¬ p.1 ≤ p.2
  let e : Fin bad.card ≃ {p // p ∈ bad} := bad.equivFin.symm
  let L : Fin (bad.card + 1) → α → α → Prop := fun i =>
    if hi : i.val = 0 then L0
    else
      have hlt : i.val - 1 < bad.card := by
        have := i.isLt
        omega
      reversePair (e ⟨i.val - 1, hlt⟩).1
  have hL : ∀ i, IsLinearExtension (· ≤ ·) (L i) := by
    intro i
    by_cases hi : i.val = 0
    · simp only [L, hi, ↓reduceDIte]
      exact hL0
    · have hlt : i.val - 1 < bad.card := by
        have := i.isLt
        omega
      simp only [L, hi, ↓reduceDIte]
      exact (reversePair_spec (not_le_of_mem_bad (e ⟨i.val - 1, hlt⟩).2)).1
  refine ⟨bad.card + 1, Nat.succ_pos _, L, hL, ?_⟩
  intro x y
  constructor
  · intro hxy i
    exact (hL i).2.2 x y hxy
  · intro hall
    by_contra hxy
    have hmem : (x, y) ∈ bad := by simp [bad, hxy]
    let j : Fin bad.card := e.symm ⟨(x, y), hmem⟩
    have hj : j.val + 1 < bad.card + 1 := Nat.succ_lt_succ j.isLt
    have hne : ¬ (⟨j.val + 1, hj⟩ : Fin (bad.card + 1)).val = 0 := Nat.succ_ne_zero _
    have he : (e j).1 = (x, y) := congrArg Subtype.val (e.apply_symm_apply ⟨(x, y), hmem⟩)
    have hrev : ¬ L ⟨j.val + 1, hj⟩ x y := by
      simp only [L, hne, ↓reduceDIte]
      have hlt : j.val + 1 - 1 < bad.card := by omega
      have hj' : (⟨j.val + 1 - 1, hlt⟩ : Fin bad.card) = j := Fin.ext (Nat.add_sub_cancel j.val 1)
      simpa [hj', he] using (reversePair_spec (p := (x, y)) hxy).2.2
    exact hrev (hall ⟨j.val + 1, hj⟩)

/-- The order dimension of a finite poset is the size of some realizer. -/
@[category API, AMS 6]
theorem exists_realizer_orderDim [Fintype α] [PartialOrder α] [DecidableEq α] [DecidableLE α] :
    ∃ L : Fin (orderDim α) → α → α → Prop, IsRealizer L := by
  obtain ⟨d, hd, L, hL⟩ := exists_isRealizer (α := α)
  exact (Nat.sInf_mem
    (s := {d : ℕ | 0 < d ∧ ∃ L : Fin d → α → α → Prop, IsRealizer L}) ⟨d, hd, ⟨L, hL⟩⟩).2

/-- A finite poset has positive order dimension. -/
@[category API, AMS 6]
theorem one_le_orderDim [Fintype α] [PartialOrder α] [DecidableEq α] [DecidableLE α] :
    1 ≤ orderDim α := by
  obtain ⟨d, hd, L, hL⟩ := exists_isRealizer (α := α)
  have hmem : orderDim α ∈ {d : ℕ | 0 < d ∧ ∃ L : Fin d → α → α → Prop, IsRealizer L} :=
    Nat.sInf_mem ⟨d, hd, ⟨L, hL⟩⟩
  exact hmem.1

/-- A finite chain has order dimension one. -/
@[category test, AMS 6]
theorem orderDim_fin_three : orderDim (Fin 3) = 1 := by
  have hreal : IsRealizer (α := Fin 3) (d := 1) fun _ => (· ≤ ·) := by
    refine ⟨fun _ => isLinearExtension_self, fun x y => ?_⟩
    simp
  have hle : orderDim (Fin 3) ≤ 1 := Nat.sInf_le ⟨Nat.succ_pos _, _, hreal⟩
  have hge : 1 ≤ orderDim (Fin 3) := one_le_orderDim
  omega

/-- A singleton has order dimension one. -/
@[category test, AMS 6]
theorem orderDim_fin_one : orderDim (Fin 1) = 1 := by
  have hreal : IsRealizer (α := Fin 1) (d := 1) fun _ => (· ≤ ·) := by
    refine ⟨fun _ => isLinearExtension_self, fun x y => ?_⟩
    simp
  have hle : orderDim (Fin 1) ≤ 1 := Nat.sInf_le ⟨Nat.succ_pos _, _, hreal⟩
  have hge : 1 ≤ orderDim (Fin 1) := one_le_orderDim
  omega

/-- A two-element antichain. -/
inductive TwoAntichain where
  | a | b
  deriving DecidableEq

instance : Fintype TwoAntichain where
  elems := {.a, .b}
  complete x := by cases x <;> simp

instance : PartialOrder TwoAntichain where
  le x y := x = y
  le_refl _ := rfl
  le_trans _ _ _ hxy hyz := hxy.trans hyz
  le_antisymm _ _ h _ := h

instance : DecidableLE TwoAntichain := fun x y => decidable_of_iff (x = y) Iff.rfl

/-- The increasing enumeration of the two-element antichain. -/
def twoAntichainRank : TwoAntichain → Fin 2
  | .a => 0
  | .b => 1

@[category API, AMS 6]
lemma twoAntichainRank_injective : Function.Injective twoAntichainRank := by
  intro x y h
  cases x <;> cases y <;> simp [twoAntichainRank] at h ⊢

@[category API, AMS 6]
lemma isLinearOrder_rank :
    IsLinearOrder TwoAntichain fun x y => twoAntichainRank x ≤ twoAntichainRank y where
  refl _ := le_rfl
  trans _ _ _ := le_trans
  antisymm _ _ h1 h2 := twoAntichainRank_injective (le_antisymm h1 h2)
  total _ _ := le_total _ _

@[category API, AMS 6]
lemma isLinearOrder_rank_rev :
    IsLinearOrder TwoAntichain fun x y => twoAntichainRank y ≤ twoAntichainRank x where
  refl _ := le_rfl
  trans _ _ _ hxy hyz := le_trans hyz hxy
  antisymm _ _ h1 h2 := twoAntichainRank_injective (le_antisymm h2 h1)
  total _ _ := (le_total _ _).symm

/-- The two-element antichain has order dimension two. -/
@[category test, AMS 6]
theorem orderDim_twoAntichain : orderDim TwoAntichain = 2 := by
  let L0 : TwoAntichain → TwoAntichain → Prop := fun x y => twoAntichainRank x ≤ twoAntichainRank y
  let L1 : TwoAntichain → TwoAntichain → Prop := fun x y => twoAntichainRank y ≤ twoAntichainRank x
  let L : Fin 2 → TwoAntichain → TwoAntichain → Prop := fun i => if i = 0 then L0 else L1
  have hreal : IsRealizer (α := TwoAntichain) L := by
    refine ⟨fun i => ?_, fun x y => ?_⟩
    · by_cases hi : i = 0
      · subst hi
        refine ⟨inferInstance, isLinearOrder_rank, ?_⟩
        intro u v huv
        change u = v at huv
        subst huv
        exact le_rfl
      · have : i = 1 := Fin.eq_one_of_ne_zero i hi
        subst this
        refine ⟨inferInstance, isLinearOrder_rank_rev, ?_⟩
        intro u v huv
        change u = v at huv
        subst huv
        exact le_rfl
    · constructor
      · intro hxy i
        have : x = y := hxy
        subst this
        by_cases hi : i = 0 <;> simp [L, hi, L0, L1]
      · intro hall
        have h0 : L0 x y := by simpa [L] using hall 0
        have h1 : L1 x y := by simpa [L] using hall 1
        exact twoAntichainRank_injective (le_antisymm h0 h1)
  have hle : orderDim TwoAntichain ≤ 2 := Nat.sInf_le ⟨by decide, L, hreal⟩
  obtain ⟨R, hR⟩ := exists_realizer_orderDim (α := TwoAntichain)
  have hge : 2 ≤ orderDim TwoAntichain := by
    by_contra hlt
    have h01 : ¬ TwoAntichain.a ≤ TwoAntichain.b := by
      change ¬ TwoAntichain.a = TwoAntichain.b
      decide
    have h10 : ¬ TwoAntichain.b ≤ TwoAntichain.a := by
      change ¬ TwoAntichain.b = TwoAntichain.a
      decide
    match hdim : orderDim TwoAntichain with
    | 0 =>
      have : TwoAntichain.a ≤ TwoAntichain.b := (hR.2 _ _).2 fun i => by
        have : i.val < 0 := by simpa [hdim] using i.isLt
        omega
      exact h01 this
    | 1 =>
      let i0 : Fin (orderDim TwoAntichain) := ⟨0, by omega⟩
      have htot := (hR.1 i0).2.1.total (a := TwoAntichain.a) (b := TwoAntichain.b)
      rcases htot with h | h
      · exact h01 ((hR.2 _ _).2 fun i => by
          have : i = i0 := Fin.ext (by
            have : i.val < 1 := by simpa [hdim] using i.isLt
            omega)
          simpa [this] using h)
      · exact h10 ((hR.2 _ _).2 fun i => by
          have : i = i0 := Fin.ext (by
            have : i.val < 1 := by simpa [hdim] using i.isLt
            omega)
          simpa [this] using h)
    | n + 2 =>
      omega
  omega

/-- Any two distinct elements of the three-element chain form a removable pair. -/
@[category test, AMS 6]
theorem isRemovablePair_fin_three : IsRemovablePair (0 : Fin 3) 1 := by
  refine ⟨by decide, ?_⟩
  have hdim : orderDim (Fin 3) = 1 := orderDim_fin_three
  have hle : orderDim (DeletePair (Fin 3) 0 1) ≤ 1 := by
    have hreal : IsRealizer (α := DeletePair (Fin 3) 0 1) (d := 1) fun _ => (· ≤ ·) := by
      refine ⟨fun _ => ⟨inferInstance, ?_, fun _ _ h => h⟩, fun x y => by simp⟩
      refine { (inferInstance : IsPartialOrder (DeletePair (Fin 3) 0 1) (· ≤ ·)) with
        total := fun x y => ?_ }
      have hx : x.1 = 2 := by
        apply Fin.ext
        have hx0 : x.1.val ≠ 0 := fun h => x.2.1 (Fin.ext h)
        have hx1 : x.1.val ≠ 1 := fun h => x.2.2 (Fin.ext h)
        have : x.1.val < 3 := x.1.isLt
        omega
      have hy : y.1 = 2 := by
        apply Fin.ext
        have hy0 : y.1.val ≠ 0 := fun h => y.2.1 (Fin.ext h)
        have hy1 : y.1.val ≠ 1 := fun h => y.2.2 (Fin.ext h)
        have : y.1.val < 3 := y.1.isLt
        omega
      exact Or.inl (le_of_eq (Subtype.ext (hx.trans hy.symm)))
    exact Nat.sInf_le ⟨Nat.succ_pos _, _, hreal⟩
  omega

/-- The three-element chain has a removable pair. -/
@[category test, AMS 6]
theorem exists_removablePair_fin_three : ∃ x y : Fin 3, IsRemovablePair x y :=
  ⟨0, 1, isRemovablePair_fin_three⟩

end RemovablePairConjecture
