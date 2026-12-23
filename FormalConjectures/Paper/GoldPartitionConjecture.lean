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
# The Gold partition conjecture

Peczarski conjectured that every finite poset that is not a chain admits two comparisons, fixed
before their outcomes are known, such that for every sequence of answers the numbers of linear
extensions remaining after the first comparison and after both comparisons sum to at most the
original number of linear extensions. The conjecture implies the $1/3$–$2/3$ conjecture. It is
known for several special classes, including width two, semiorders, and $6$-thin posets. It has
been verified for every poset on at most $14$ elements. A December 2026 preprint claims the
width-three case. The conjecture for posets of arbitrary width remains open.

*References:*
* M. Peczarski, *The Gold Partition Conjecture*, Order 23 (2006), 89–95.
* M. Peczarski, research note, *The Gold Partition Conjecture*,
  https://mimuw.edu.pl/~marpe/research/index.html.
* A. Gupta, *Balance constants, majority cycles, and the Gold partition conjecture through
  fourteen elements*, arXiv:2607.23926, 2026.
* C. D. Long, *Gold partitions and balanced comparisons in partially ordered sets of width
  three*, 2026.
-/

@[expose] public section

set_option linter.style.haveILetI false

namespace GoldPartitionConjecture

/-- A linear extension is a bijection onto `Fin n` that preserves the partial order. -/
def IsLinearExtension {α : Type*} [PartialOrder α] {n : ℕ} (e : α ≃ Fin n) : Prop :=
  ∀ x y, x ≤ y → e x ≤ e y

/-- The number of linear extensions of a finite poset. -/
noncomputable def extensionCount (α : Type*) [Fintype α] [PartialOrder α] : ℕ :=
  Nat.card {e : α ≃ Fin (Fintype.card α) // IsLinearExtension e}

/-- The number of linear extensions in which `x` precedes `y`. -/
noncomputable def precedesCount {α : Type*} [Fintype α] [PartialOrder α] (x y : α) : ℕ :=
  Nat.card {e : α ≃ Fin (Fintype.card α) // IsLinearExtension e ∧ e x < e y}

/-- The number of linear extensions compatible with two prescribed comparisons. -/
noncomputable def precedesBothCount {α : Type*} [Fintype α] [PartialOrder α]
    (a b c d : α) : ℕ :=
  Nat.card {e : α ≃ Fin (Fintype.card α) //
    IsLinearExtension e ∧ e a < e b ∧ e c < e d}

/-- A finite poset is a chain when every pair of elements is comparable. -/
def IsChain (α : Type*) [PartialOrder α] : Prop :=
  ∀ x y : α, x ≤ y ∨ y ≤ x

/-- The number of extensions left after the first answer and after both answers. -/
noncomputable def remainingCounts {α : Type*} [Fintype α] [PartialOrder α]
    (a b c d : α) (firstAB secondCD : Bool) : ℕ × ℕ :=
  let t1 := if firstAB then precedesCount a b else precedesCount b a
  let t2 :=
    if firstAB then
      if secondCD then precedesBothCount a b c d else precedesBothCount a b d c
    else if secondCD then precedesBothCount b a c d else precedesBothCount b a d c
  (t1, t2)

/-- Two fixed comparisons form a Gold partition when every answer sequence satisfies the inequality. -/
def IsGoldPartition {α : Type*} [Fintype α] [PartialOrder α] (a b c d : α) : Prop :=
  a ≠ b ∧ c ≠ d ∧
    ∀ firstAB secondCD : Bool,
      let counts := remainingCounts a b c d firstAB secondCD
      counts.1 + counts.2 ≤ extensionCount α

/--
**The Gold partition conjecture.**

Every finite poset that is not a chain has two comparisons, fixed in advance, such that for every
sequence of answers the remaining linear-extension counts satisfy `t₀ ≥ t₁ + t₂`.
-/
@[category research open, AMS 6]
theorem gold_partition_conjecture (α : Type*) [Fintype α] [PartialOrder α]
    (hchain : ¬ IsChain α) :
    ∃ a b c d : α, IsGoldPartition a b c d := by
  sorry

/-- Opposite outcomes of one comparison partition the linear extensions. -/
@[category test, AMS 6]
theorem precedesCount_add_swap {α : Type*} [Fintype α] [PartialOrder α]
    {x y : α} (hxy : x ≠ y) :
    precedesCount x y + precedesCount y x = extensionCount α := by
  classical
  let toSum : {e : α ≃ Fin (Fintype.card α) // IsLinearExtension e} →
      {e : α ≃ Fin (Fintype.card α) // IsLinearExtension e ∧ e x < e y} ⊕
        {e : α ≃ Fin (Fintype.card α) // IsLinearExtension e ∧ e y < e x} :=
    fun e =>
      if h : e.1 x < e.1 y then Sum.inl ⟨e.1, e.2, h⟩
      else Sum.inr ⟨e.1, e.2, lt_of_le_of_ne (le_of_not_gt h) (fun hyx =>
        hxy (e.1.injective hyx.symm))⟩
  let fromSum : {e : α ≃ Fin (Fintype.card α) // IsLinearExtension e ∧ e x < e y} ⊕
      {e : α ≃ Fin (Fintype.card α) // IsLinearExtension e ∧ e y < e x} →
        {e : α ≃ Fin (Fintype.card α) // IsLinearExtension e} :=
    fun s => match s with
      | Sum.inl e => ⟨e.1, e.2.1⟩
      | Sum.inr e => ⟨e.1, e.2.1⟩
  have hleft : Function.LeftInverse fromSum toSum := by
    intro e
    by_cases h : e.1 x < e.1 y <;> simp [toSum, fromSum, h]
  have hright : Function.RightInverse fromSum toSum := by
    intro s
    cases s with
    | inl e =>
      simp [toSum, fromSum, e.2.2]
    | inr e =>
      have hnot : ¬ e.1 x < e.1 y := fun h => lt_asymm h e.2.2
      simp [toSum, fromSum, hnot]
  have hequiv := Equiv.ofBijective toSum ⟨hleft.injective, hright.surjective⟩
  have hfinite : Finite (α ≃ Fin (Fintype.card α)) := inferInstance
  rw [precedesCount, precedesCount, extensionCount, ← Nat.card_sum, Nat.card_congr hequiv.symm]

/-- The equality order on `Fin 2` is an antichain. -/
@[reducible] def antichainOrder : PartialOrder (Fin 2) where
  le := Eq
  lt := fun _ _ => False
  le_refl := Eq.refl
  le_trans := fun _ _ _ hxy hyz => hxy.trans hyz
  lt_iff_le_not_ge := by
    intro x y
    constructor
    · intro h
      exact h.elim
    · intro h
      exact (h.2 h.1.symm).elim
  le_antisymm := fun _ _ h _ => h

/-- The two-element antichain has two linear extensions. -/
@[category test, AMS 6]
theorem antichain_extensionCount : @extensionCount (Fin 2) _ antichainOrder = 2 := by
  classical
  letI := antichainOrder
  have hall : ∀ e : Fin 2 ≃ Fin (Fintype.card (Fin 2)), IsLinearExtension e := by
    intro e x y hxy
    have hxy' : x = y := hxy
    simp [hxy']
  have hcard : Fintype.card (Fin 2) = 2 := Fintype.card_fin 2
  let eqv : (Fin 2 ≃ Fin (Fintype.card (Fin 2))) ≃ (Fin 2 ≃ Fin 2) :=
    Equiv.equivCongr (Equiv.refl _) (finCongr hcard)
  have hsub : Nat.card {e : Fin 2 ≃ Fin (Fintype.card (Fin 2)) // IsLinearExtension e} =
      Nat.card (Fin 2 ≃ Fin (Fintype.card (Fin 2))) :=
    Nat.card_congr (Equiv.subtypeUnivEquiv hall)
  rw [extensionCount, hsub, Nat.card_eq_fintype_card, Fintype.card_congr eqv,
    Fintype.card_equiv (Equiv.refl (Fin 2)), Fintype.card_fin]
  decide

/-- The standard chain on `Fin 2` has one linear extension. -/
@[category test, AMS 6]
theorem chain_extensionCount : extensionCount (Fin 2) = 1 := by
  classical
  let canon : Fin 2 ≃ Fin (Fintype.card (Fin 2)) :=
    finCongr (Fintype.card_fin 2).symm
  have hcanon : ∀ i : Fin 2, (canon i).1 = i.1 := by
    intro i
    simp [canon]
  have huniq : ∀ e : Fin 2 ≃ Fin (Fintype.card (Fin 2)),
      IsLinearExtension e → e = canon := by
    intro e he
    have hcard : Fintype.card (Fin 2) = 2 := Fintype.card_fin 2
    have h0 : e 0 < e 1 := by
      have hle : e 0 ≤ e 1 := he 0 1 (by decide)
      have hne : e 0 ≠ e 1 := fun h => Fin.zero_ne_one (e.injective h)
      exact lt_of_le_of_ne hle hne
    have hval0 : (e 0).1 = 0 := by
      have hlt : (e 0).1 < 2 := by simpa [hcard] using (e 0).2
      have h1lt : (e 1).1 < 2 := by simpa [hcard] using (e 1).2
      have h01 : (e 0).1 < (e 1).1 := h0
      omega
    have hval1 : (e 1).1 = 1 := by
      have hlt : (e 0).1 < 2 := by simpa [hcard] using (e 0).2
      have h1lt : (e 1).1 < 2 := by simpa [hcard] using (e 1).2
      have h01 : (e 0).1 < (e 1).1 := h0
      omega
    apply Equiv.ext
    intro i
    apply Fin.ext
    fin_cases i
    · exact hval0.trans (hcanon 0).symm
    · exact hval1.trans (hcanon 1).symm
  have hmem : IsLinearExtension canon := by
    intro x y hxy
    have : (canon x).1 ≤ (canon y).1 := by
      simpa [hcanon] using hxy
    exact this
  have hsub : Nat.card {e : Fin 2 ≃ Fin (Fintype.card (Fin 2)) // IsLinearExtension e} = 1 := by
    let only : {e : Fin 2 ≃ Fin (Fintype.card (Fin 2)) // IsLinearExtension e} ≃ Unit :=
      { toFun := fun _ => ()
        invFun := fun _ => ⟨canon, hmem⟩
        left_inv := fun e => Subtype.ext (huniq e.1 e.2).symm
        right_inv := fun _ => rfl }
    rw [Nat.card_congr only, Nat.card_unique]
  simpa [extensionCount] using hsub

/-- The two-element antichain admits a Gold partition. -/
@[category test, AMS 6]
theorem antichain_gold_partition :
    @IsGoldPartition (Fin 2) _ antichainOrder 0 1 0 1 := by
  classical
  letI : PartialOrder (Fin 2) := antichainOrder
  have hcount : extensionCount (Fin 2) = 2 := antichain_extensionCount
  let idExt : Fin 2 ≃ Fin (Fintype.card (Fin 2)) :=
    (Equiv.refl (Fin 2)).trans (finCongr (Fintype.card_fin 2).symm)
  let swapExt : Fin 2 ≃ Fin (Fintype.card (Fin 2)) :=
    (Equiv.swap (0 : Fin 2) 1).trans (finCongr (Fintype.card_fin 2).symm)
  have hid : IsLinearExtension idExt := by
    intro x y hxy
    have : x = y := hxy
    simp [this]
  have hswap : IsLinearExtension swapExt := by
    intro x y hxy
    have : x = y := hxy
    simp [this]
  have hidlt : idExt 0 < idExt 1 := by
    change (0 : ℕ) < 1
    decide
  have hswaplt : swapExt 1 < swapExt 0 := by
    change (0 : ℕ) < 1
    decide
  have hfinite : Finite (Fin 2 ≃ Fin (Fintype.card (Fin 2))) := inferInstance
  have hpos01 : 0 < precedesCount (0 : Fin 2) 1 := by
    have : Nonempty {e : Fin 2 ≃ Fin (Fintype.card (Fin 2)) //
        IsLinearExtension e ∧ e 0 < e 1} := ⟨⟨idExt, hid, hidlt⟩⟩
    have : Finite (Fin 2 ≃ Fin (Fintype.card (Fin 2))) := inferInstance
    exact Nat.card_pos
  have hpos10 : 0 < precedesCount (1 : Fin 2) 0 := by
    have : Nonempty {e : Fin 2 ≃ Fin (Fintype.card (Fin 2)) //
        IsLinearExtension e ∧ e 1 < e 0} := ⟨⟨swapExt, hswap, hswaplt⟩⟩
    have : Finite (Fin 2 ≃ Fin (Fintype.card (Fin 2))) := inferInstance
    exact Nat.card_pos
  have hsum := precedesCount_add_swap (α := Fin 2) (x := 0) (y := 1) (by decide)
  have h01 : precedesCount (0 : Fin 2) 1 = 1 := by omega
  have h10 : precedesCount (1 : Fin 2) 0 = 1 := by omega
  have hle01 : precedesBothCount (0 : Fin 2) 1 0 1 ≤ precedesCount (0 : Fin 2) 1 := by
    have : Finite {e : Fin 2 ≃ Fin (Fintype.card (Fin 2)) //
        IsLinearExtension e ∧ e 0 < e 1} := inferInstance
    let f : {e : Fin 2 ≃ Fin (Fintype.card (Fin 2)) //
        IsLinearExtension e ∧ e 0 < e 1 ∧ e 0 < e 1} →
        {e : Fin 2 ≃ Fin (Fintype.card (Fin 2)) // IsLinearExtension e ∧ e 0 < e 1} :=
      fun e => ⟨e.1, e.2.1, e.2.2.1⟩
    refine Nat.card_le_card_of_injective f ?_
    intro a b h
    have hval : (f a).1 = (f b).1 := congrArg Subtype.val h
    exact Subtype.ext hval
  have hposBoth01 : 0 < precedesBothCount (0 : Fin 2) 1 0 1 := by
    have : Nonempty {e : Fin 2 ≃ Fin (Fintype.card (Fin 2)) //
        IsLinearExtension e ∧ e 0 < e 1 ∧ e 0 < e 1} := ⟨⟨idExt, hid, hidlt, hidlt⟩⟩
    have : Finite (Fin 2 ≃ Fin (Fintype.card (Fin 2))) := inferInstance
    exact Nat.card_pos
  have hboth01 : precedesBothCount (0 : Fin 2) 1 0 1 = 1 := by omega
  have hle10 : precedesBothCount (1 : Fin 2) 0 1 0 ≤ precedesCount (1 : Fin 2) 0 := by
    have : Finite {e : Fin 2 ≃ Fin (Fintype.card (Fin 2)) //
        IsLinearExtension e ∧ e 1 < e 0} := inferInstance
    let f : {e : Fin 2 ≃ Fin (Fintype.card (Fin 2)) //
        IsLinearExtension e ∧ e 1 < e 0 ∧ e 1 < e 0} →
        {e : Fin 2 ≃ Fin (Fintype.card (Fin 2)) // IsLinearExtension e ∧ e 1 < e 0} :=
      fun e => ⟨e.1, e.2.1, e.2.2.1⟩
    refine Nat.card_le_card_of_injective f ?_
    intro a b h
    have hval : (f a).1 = (f b).1 := congrArg Subtype.val h
    exact Subtype.ext hval
  have hposBoth10 : 0 < precedesBothCount (1 : Fin 2) 0 1 0 := by
    have : Nonempty {e : Fin 2 ≃ Fin (Fintype.card (Fin 2)) //
        IsLinearExtension e ∧ e 1 < e 0 ∧ e 1 < e 0} := ⟨⟨swapExt, hswap, hswaplt, hswaplt⟩⟩
    have : Finite (Fin 2 ≃ Fin (Fintype.card (Fin 2))) := inferInstance
    exact Nat.card_pos
  have hboth10 : precedesBothCount (1 : Fin 2) 0 1 0 = 1 := by omega
  have hempty : IsEmpty {e : Fin 2 ≃ Fin (Fintype.card (Fin 2)) //
      IsLinearExtension e ∧ e 0 < e 1 ∧ e 1 < e 0} :=
    ⟨fun e => lt_asymm e.2.2.1 e.2.2.2⟩
  have hempty' : IsEmpty {e : Fin 2 ≃ Fin (Fintype.card (Fin 2)) //
      IsLinearExtension e ∧ e 1 < e 0 ∧ e 0 < e 1} :=
    ⟨fun e => lt_asymm e.2.2.1 e.2.2.2⟩
  have hboth_contra : precedesBothCount (0 : Fin 2) 1 1 0 = 0 :=
    @Nat.card_of_isEmpty _ hempty
  have hboth_contra' : precedesBothCount (1 : Fin 2) 0 0 1 = 0 :=
    @Nat.card_of_isEmpty _ hempty'
  refine ⟨Fin.zero_ne_one, Fin.zero_ne_one, ?_⟩
  intro firstAB secondCD
  cases firstAB <;> cases secondCD <;>
    simp [remainingCounts, hcount, h01, h10, hboth01, hboth10, hboth_contra, hboth_contra']

end GoldPartitionConjecture
