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

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Nat.Find

/-!
# Roommates matchings and rank-improvement stability

A matching is an involution: fixed points represent single agents. Acceptability is given by
an undirected graph. Rank functions are only compared on acceptable partners and the current
assignment, so values on unacceptable partners are immaterial for acceptable matchings.

Reference: A. Fanelli and L. Moscardelli, *Approximately Stable Matching*, Section 2,
https://doi.org/10.3233/FAIA251234.
-/

@[expose] public section

namespace Roommates

/-- A possibly partial matching, with fixed points representing single agents. -/
abbrev Matching (α : Type*) := {μ : Equiv.Perm α // Function.Involutive μ}

/-- Matchings form a finite type when the agents do. -/
instance {α : Type*} [Fintype α] [DecidableEq α] : Fintype (Matching α) := by
  letI : DecidablePred (fun μ : Equiv.Perm α ↦ Function.Involutive μ) := fun μ ↦ by
    unfold Function.Involutive
    infer_instance
  exact Subtype.fintype _

/-- The matching in which every agent is single. -/
def emptyMatching (α : Type*) : Matching α := ⟨Equiv.refl α, fun _ ↦ rfl⟩

/-- Every matched pair must be an edge of the acceptability graph. -/
def IsAcceptable {α : Type*} (G : SimpleGraph α) (μ : Matching α) : Prop :=
  ∀ i, μ.val i = i ∨ G.Adj i (μ.val i)

/-- An acceptable pair blocks when both endpoints strictly prefer it to their assignments. -/
def IsBlockingPair {α : Type*} (G : SimpleGraph α) (rank : α → α → ℕ)
    (μ : Matching α) (i j : α) : Prop :=
  G.Adj i j ∧ μ.val i ≠ j ∧ rank i j < rank i (μ.val i) ∧ rank j i < rank j (μ.val j)

/-- A stable matching is acceptable and has no blocking pair. -/
def IsStable {α : Type*} (G : SimpleGraph α) (rank : α → α → ℕ)
    (μ : Matching α) : Prop :=
  IsAcceptable G μ ∧ ∀ i j, ¬ IsBlockingPair G rank μ i j

/-- An acceptable pair $k$-blocks if both agents gain at least $k$ rank positions. -/
def IsKBlockingPair {α : Type*} (G : SimpleGraph α) (rank : α → α → ℕ)
    (k : ℕ) (μ : Matching α) (i j : α) : Prop :=
  G.Adj i j ∧ μ.val i ≠ j ∧
    rank i j + k ≤ rank i (μ.val i) ∧ rank j i + k ≤ rank j (μ.val j)

/-- A $k$-stable matching is acceptable and has no $k$-blocking pair. -/
def IsKStable {α : Type*} (G : SimpleGraph α) (rank : α → α → ℕ)
    (k : ℕ) (μ : Matching α) : Prop :=
  IsAcceptable G μ ∧ ∀ i j, ¬ IsKBlockingPair G rank k μ i j

/-- The matching with all agents single is acceptable. -/
theorem isAcceptable_emptyMatching {α : Type*} (G : SimpleGraph α) :
    IsAcceptable G (emptyMatching α) := fun _ ↦ Or.inl rfl

/-- Improvement by one position is ordinary strict improvement. -/
@[simp] theorem isKBlockingPair_one {α : Type*} (G : SimpleGraph α)
    (rank : α → α → ℕ) (μ : Matching α) (i j : α) :
    IsKBlockingPair G rank 1 μ i j ↔ IsBlockingPair G rank μ i j := by
  simp [IsKBlockingPair, IsBlockingPair, Nat.add_one_le_iff]

/-- One-stability is ordinary stability. -/
@[simp] theorem isKStable_one {α : Type*} (G : SimpleGraph α)
    (rank : α → α → ℕ) (μ : Matching α) :
    IsKStable G rank 1 μ ↔ IsStable G rank μ := by
  simp [IsKStable, IsStable]

/-- Monotonicity of $k$-stability in the threshold $k$. -/
theorem IsKStable.mono {α : Type*} {G : SimpleGraph α} {rank : α → α → ℕ}
    {k₁ k₂ : ℕ} {μ : Matching α} (hk : k₁ ≤ k₂) (h : IsKStable G rank k₁ μ) :
    IsKStable G rank k₂ μ := by
  refine ⟨h.1, fun i j ⟨hadj, hne, hi, hj⟩ ↦ h.2 i j ⟨hadj, hne, ?_, ?_⟩⟩ <;> omega

/-- Construct a `Matching α` from an involutive function `f : α → α`. -/
def Matching.ofInvolutive {α : Type*} (f : α → α) (hf : Function.Involutive f) : Matching α :=
  ⟨⟨f, f, hf, hf⟩, hf⟩

@[simp] theorem Matching.ofInvolutive_apply {α : Type*} (f : α → α)
    (hf : Function.Involutive f) (x : α) :
    (Matching.ofInvolutive f hf).val x = f x :=
  rfl

/-- On the complete acceptability graph `⊤`, every matching is acceptable. -/
theorem isAcceptable_top {α : Type*} (μ : Matching α) :
    IsAcceptable (⊤ : SimpleGraph α) μ := by
  intro i
  by_cases h : μ.val i = i
  · exact Or.inl h
  · exact Or.inr ((SimpleGraph.top_adj _ _).2 (Ne.symm h))

/-- Complete strict preferences, with the agent's own name ranked last. -/
structure CompleteProfile (n : ℕ) where
  /-- Permutations map candidate labels to zero-based ranks. -/
  rank : Fin n → Equiv.Perm (Fin n)
  /-- Being single is worse than every other assignment. -/
  self_last : ∀ i, (rank i i).val + 1 = n

/-- A complete profile exists at every size, by swapping each agent's own label to last. -/
def CompleteProfile.canonical (n : ℕ) : CompleteProfile n where
  rank i := Equiv.swap i ⟨n - 1, by have := i.isLt; omega⟩
  self_last i := by
    simp only [Equiv.swap_apply_left]
    have := i.isLt
    omega

/-- One-based ranks, assigning rank $n$ to being single. -/
def CompleteProfile.partnerRank {n : ℕ} (p : CompleteProfile n) (i j : Fin n) : ℕ :=
  (p.rank i j).val + 1

/-- Being single has rank equal to the number of agents. -/
@[simp] theorem CompleteProfile.partnerRank_self {n : ℕ} (p : CompleteProfile n) (i : Fin n) :
    p.partnerRank i i = n := p.self_last i

/-- All assigned ranks are positive. -/
theorem CompleteProfile.partnerRank_pos {n : ℕ} (p : CompleteProfile n) (i j : Fin n) :
    0 < p.partnerRank i j := Nat.zero_lt_succ _

/-- All assigned ranks are at most the number of agents. -/
theorem CompleteProfile.partnerRank_le {n : ℕ} (p : CompleteProfile n) (i j : Fin n) :
    p.partnerRank i j ≤ n := (p.rank i j).isLt

/-- For each agent `i`, `partnerRank i` is injective. -/
theorem CompleteProfile.partnerRank_injective {n : ℕ} (p : CompleteProfile n) (i : Fin n) :
    Function.Injective (p.partnerRank i) := by
  intro j₁ j₂ h
  unfold partnerRank at h
  exact (p.rank i).injective (Fin.ext (by omega))

/-- Every distinct candidate `j ≠ i` has rank strictly less than `n`. -/
theorem CompleteProfile.partnerRank_lt_card_of_ne {n : ℕ}
    (p : CompleteProfile n) {i j : Fin n} (hne : j ≠ i) :
    p.partnerRank i j < n := by
  have hle := p.partnerRank_le i j
  have hne_rk : p.partnerRank i j ≠ n := fun h ↦
    hne (p.partnerRank_injective i (h.trans (p.partnerRank_self i).symm))
  omega

/-- A gain of $n$ positions is impossible with one-based ranks in a market of size $n$. -/
theorem CompleteProfile.not_isKBlockingPair_card {n : ℕ} (p : CompleteProfile n)
    (μ : Matching (Fin n)) (i j : Fin n) :
    ¬ IsKBlockingPair ⊤ p.partnerRank n μ i j := by
  rintro ⟨_, _, hi, _⟩
  have hbound := p.partnerRank_le i (μ.val i)
  have hpositive : 0 < p.partnerRank i j := Nat.zero_lt_succ _
  omega

/-- Every complete preference profile admits a positive stability threshold. -/
theorem exists_stabilityThreshold (n : ℕ) :
    ∃ k : ℕ, 0 < k ∧ ∀ p : CompleteProfile n,
      ∃ μ : Matching (Fin n), IsKStable ⊤ p.partnerRank k μ := by
  refine ⟨n + 1, Nat.zero_lt_succ _, fun p ↦ ⟨emptyMatching _, ?_⟩⟩
  refine ⟨isAcceptable_emptyMatching _, fun i j h ↦ ?_⟩
  have hbound := p.partnerRank_le i ((emptyMatching (Fin n)).val i)
  have hpositive : 0 < p.partnerRank i j := Nat.zero_lt_succ _
  rcases h with ⟨_, _, hi, _⟩
  omega

open scoped Classical in
/-- The least positive $k$ for which every complete profile has a $k$-stable matching. -/
noncomputable def stabilityThreshold (n : ℕ) : ℕ :=
  Nat.find (exists_stabilityThreshold n)

/-- The threshold is positive and guarantees existence for every complete profile. -/
theorem stabilityThreshold_spec (n : ℕ) :
    0 < stabilityThreshold n ∧ ∀ p : CompleteProfile n,
      ∃ μ : Matching (Fin n), IsKStable ⊤ p.partnerRank (stabilityThreshold n) μ := by
  classical
  exact Nat.find_spec (exists_stabilityThreshold n)

/-- Any positive universal existence bound is at least the threshold. -/
theorem stabilityThreshold_le {n k : ℕ} (hk : 0 < k)
    (h : ∀ p : CompleteProfile n, ∃ μ : Matching (Fin n), IsKStable ⊤ p.partnerRank k μ) :
    stabilityThreshold n ≤ k := by
  classical
  exact Nat.find_min' (exists_stabilityThreshold n) ⟨hk, h⟩

/-- Witness lower bound: if some profile `p` admits no $k$-stable matching, then
`k + 1 ≤ stabilityThreshold n`. -/
theorem le_stabilityThreshold_of_witness {n k : ℕ} (p : CompleteProfile n)
    (h : ∀ μ : Matching (Fin n), ¬ IsKStable ⊤ p.partnerRank k μ) :
    k + 1 ≤ stabilityThreshold n := by
  by_contra hlt
  obtain ⟨μ, hμ⟩ := (stabilityThreshold_spec n).2 p
  exact h μ (hμ.mono (by omega))

/-- Zero agents vacuously have stability threshold `1`. -/
theorem stabilityThreshold_zero : stabilityThreshold 0 = 1 := by
  apply Nat.le_antisymm
  · apply stabilityThreshold_le (by decide)
    intro p
    exact ⟨emptyMatching _, isAcceptable_emptyMatching _, fun i ↦ Fin.elim0 i⟩
  · exact (stabilityThreshold_spec 0).1

/-- In a nonempty market, a gain of the full market size is a universal existence bound. -/
theorem stabilityThreshold_le_card {n : ℕ} (hn : 0 < n) : stabilityThreshold n ≤ n := by
  apply stabilityThreshold_le hn
  intro p
  exact ⟨emptyMatching _, isAcceptable_emptyMatching _, p.not_isKBlockingPair_card _⟩

/-- A single agent has no possible blocking pair. -/
theorem stabilityThreshold_one : stabilityThreshold 1 = 1 := by
  apply Nat.le_antisymm
  · apply stabilityThreshold_le (by decide)
    intro p
    refine ⟨emptyMatching _, isAcceptable_emptyMatching _, ?_⟩
    intro i j h
    have hij : i = j := Subsingleton.elim _ _
    subst j
    exact h.2.1 rfl
  · exact (stabilityThreshold_spec 1).1

/-- Two agents can always be matched to each other. -/
theorem stabilityThreshold_two : stabilityThreshold 2 = 1 := by
  apply Nat.le_antisymm
  · apply stabilityThreshold_le (by decide)
    intro p
    let μ : Matching (Fin 2) := ⟨Equiv.swap 0 1, Equiv.swap_apply_self 0 1⟩
    refine ⟨μ, ?_, ?_⟩
    · intro i
      by_cases h : μ.val i = i
      · exact Or.inl h
      · exact Or.inr ((SimpleGraph.top_adj _ _).2 (Ne.symm h))
    · intro i j h
      have hswap : ∀ i j : Fin 2, i ≠ j → Equiv.swap 0 1 i = j := by decide
      exact h.2.1 (hswap i j ((SimpleGraph.top_adj _ _).1 h.1))
  · exact (stabilityThreshold_spec 2).1

/-- Three agents whose first choices form a directed cycle. -/
noncomputable def CompleteProfile.cyclicThree : CompleteProfile 3 where
  rank := ![Equiv.ofBijective ![2, 0, 1] (by decide),
    Equiv.ofBijective ![1, 2, 0] (by decide),
    Equiv.ofBijective ![0, 1, 2] (by decide)]
  self_last := by decide

/-- The cyclic three-agent profile has no stable matching, even when singles are allowed. -/
theorem CompleteProfile.not_isStable_cyclicThree :
    ∀ μ : Matching (Fin 3), ¬ IsStable ⊤ CompleteProfile.cyclicThree.partnerRank μ := by
  unfold IsStable IsAcceptable IsBlockingPair
  decide

/-- Lift a permutation on `Fin n` to `Fin (n + 1)` by fixing `Fin.last n`. -/
def liftPermLast {n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) where
  toFun := Fin.lastCases (Fin.last n) (fun j ↦ Fin.castSucc (σ j))
  invFun := Fin.lastCases (Fin.last n) (fun j ↦ Fin.castSucc (σ.symm j))
  left_inv x := Fin.lastCases (by simp) (fun j ↦ by simp) x
  right_inv x := Fin.lastCases (by simp) (fun j ↦ by simp) x

@[simp] theorem liftPermLast_last {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    liftPermLast σ (Fin.last n) = Fin.last n := by
  simp [liftPermLast]

@[simp] theorem liftPermLast_castSucc {n : ℕ} (σ : Equiv.Perm (Fin n)) (j : Fin n) :
    liftPermLast σ (Fin.castSucc j) = Fin.castSucc (σ j) := by
  simp [liftPermLast]

/-- Embed a `CompleteProfile n` ($n \ge 1$) into `CompleteProfile (n + 1)` by appending a dummy
agent `Fin.last n` ranked at position `n` (immediately before being single at `n + 1`). -/
def CompleteProfile.appendDummy {n : ℕ} (hn : 1 ≤ n) (p : CompleteProfile n) :
    CompleteProfile (n + 1) where
  rank := Fin.lastCases (Equiv.refl (Fin (n + 1))) (fun i ↦
    (liftPermLast (p.rank i)).trans (Equiv.swap ⟨n - 1, by omega⟩ (Fin.last n)))
  self_last x := by
    refine Fin.lastCases (by simp) (fun i ↦ ?_) x
    simp only [Fin.lastCases_castSucc, Equiv.trans_apply, liftPermLast_castSucc]
    have hself : (p.rank i i).val = n - 1 := by have := p.self_last i; omega
    have hfin : Fin.castSucc (p.rank i i) = (⟨n - 1, by omega⟩ : Fin (n + 1)) := Fin.ext hself
    rw [hfin, Equiv.swap_apply_left]
    simp

theorem CompleteProfile.appendDummy_partnerRank_castSucc_ne {n : ℕ} (hn : 1 ≤ n)
    (p : CompleteProfile n) {i j : Fin n} (hne : j ≠ i) :
    (p.appendDummy hn).partnerRank (Fin.castSucc i) (Fin.castSucc j) = p.partnerRank i j := by
  unfold partnerRank appendDummy
  simp only [Fin.lastCases_castSucc, Equiv.trans_apply, liftPermLast_castSucc]
  have hlt : p.partnerRank i j < n := p.partnerRank_lt_card_of_ne hne
  have hval : (p.rank i j).val ≠ n - 1 := by unfold partnerRank at hlt; omega
  have hne1 : Fin.castSucc (p.rank i j) ≠ (⟨n - 1, by omega⟩ : Fin (n + 1)) :=
    fun h ↦ hval (congrArg Fin.val h)
  rw [Equiv.swap_apply_of_ne_of_ne hne1 (Fin.castSucc_ne_last _)]
  rfl

theorem CompleteProfile.appendDummy_partnerRank_last {n : ℕ} (hn : 1 ≤ n)
    (p : CompleteProfile n) (i : Fin n) :
    (p.appendDummy hn).partnerRank (Fin.castSucc i) (Fin.last n) = n := by
  unfold partnerRank appendDummy
  simp only [Fin.lastCases_castSucc, Equiv.trans_apply, liftPermLast_last, Equiv.swap_apply_right]
  omega

/-- Restrict a matching on `Fin (n + 1)` to `Fin n` by leaving single any agent matched to
`Fin.last n`. -/
def Matching.restrictDummy {n : ℕ} (μ : Matching (Fin (n + 1))) : Matching (Fin n) :=
  Matching.ofInvolutive
    (fun i ↦
      if h : μ.val (Fin.castSucc i) = Fin.last n then i
      else (μ.val (Fin.castSucc i)).castPred h)
    (by
      intro i
      by_cases h1 : μ.val (Fin.castSucc i) = Fin.last n
      · simp [h1]
      · simp only [h1, ↓reduceDIte]
        set j := (μ.val (Fin.castSucc i)).castPred h1
        have hj : Fin.castSucc j = μ.val (Fin.castSucc i) := Fin.castSucc_castPred _ h1
        have hμj : μ.val (Fin.castSucc j) = Fin.castSucc i := by rw [hj, μ.prop]
        have h2 : μ.val (Fin.castSucc j) ≠ Fin.last n := hμj ▸ Fin.castSucc_ne_last i
        split
        · exact False.elim (h2 ‹_›)
        · exact Fin.castSucc_injective _ ((Fin.castSucc_castPred _ h2).trans hμj))

@[simp] theorem Matching.restrictDummy_apply {n : ℕ} (μ : Matching (Fin (n + 1))) (i : Fin n) :
    (Matching.restrictDummy μ).val i =
      if h : μ.val (Fin.castSucc i) = Fin.last n then i
      else (μ.val (Fin.castSucc i)).castPred h :=
  rfl

theorem CompleteProfile.partnerRank_restrictDummy_le {n : ℕ} (hn : 1 ≤ n)
    (p : CompleteProfile n) (μ : Matching (Fin (n + 1))) (i : Fin n) :
    p.partnerRank i ((Matching.restrictDummy μ).val i) ≤
      (p.appendDummy hn).partnerRank (Fin.castSucc i) (μ.val (Fin.castSucc i)) := by
  rw [Matching.restrictDummy_apply]
  by_cases hlast : μ.val (Fin.castSucc i) = Fin.last n
  · simp only [hlast, ↓reduceDIte, p.partnerRank_self,
      p.appendDummy_partnerRank_last hn i, le_refl]
  · simp only [hlast, ↓reduceDIte]
    set j := (μ.val (Fin.castSucc i)).castPred hlast
    have hj : Fin.castSucc j = μ.val (Fin.castSucc i) := Fin.castSucc_castPred _ hlast
    rw [← hj]
    by_cases hji : j = i
    · rw [hji]; simp
    · rw [p.appendDummy_partnerRank_castSucc_ne hn hji]

theorem IsKStable.restrictDummy {n k : ℕ} (hn : 1 ≤ n) {p : CompleteProfile n}
    {μ : Matching (Fin (n + 1))}
    (hμ : IsKStable ⊤ (p.appendDummy hn).partnerRank k μ) :
    IsKStable ⊤ p.partnerRank k (Matching.restrictDummy μ) := by
  refine ⟨isAcceptable_top _, fun i j ⟨hadj, hne_mu, hi, hj⟩ ↦ ?_⟩
  have hij : i ≠ j := (SimpleGraph.top_adj _ _).1 hadj
  have hmu_ne : μ.val (Fin.castSucc i) ≠ Fin.castSucc j := by
    intro heq
    apply hne_mu
    have hnot_last : μ.val (Fin.castSucc i) ≠ Fin.last n := heq ▸ Fin.castSucc_ne_last j
    rw [Matching.restrictDummy_apply]
    simp only [hnot_last, ↓reduceDIte]
    ext
    simp [heq]
  apply hμ.2 (Fin.castSucc i) (Fin.castSucc j)
  refine ⟨(SimpleGraph.top_adj _ _).2 (Fin.castSucc_injective _ |>.ne hij), hmu_ne, ?_, ?_⟩
  · rw [p.appendDummy_partnerRank_castSucc_ne hn hij.symm]
    exact le_trans hi (p.partnerRank_restrictDummy_le hn μ i)
  · rw [p.appendDummy_partnerRank_castSucc_ne hn hij]
    exact le_trans hj (p.partnerRank_restrictDummy_le hn μ j)

/-- Stepwise monotonicity of `stabilityThreshold` for `1 ≤ n`. -/
theorem stabilityThreshold_le_succ {n : ℕ} (hn : 1 ≤ n) :
    stabilityThreshold n ≤ stabilityThreshold (n + 1) := by
  obtain ⟨hk, hspec⟩ := stabilityThreshold_spec (n + 1)
  apply stabilityThreshold_le hk
  intro p
  obtain ⟨μ, hμ⟩ := hspec (p.appendDummy hn)
  exact ⟨Matching.restrictDummy μ, hμ.restrictDummy hn⟩

/-- Universal monotonicity: `stabilityThreshold` is monotone on `ℕ`. -/
theorem stabilityThreshold_mono : Monotone stabilityThreshold := by
  intro m n hmn
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [stabilityThreshold_zero]
    exact (stabilityThreshold_spec n).1
  · induction hmn with
    | refl => exact le_rfl
    | @step b hmb ih => exact le_trans ih (stabilityThreshold_le_succ (le_trans hm hmb))

/-- Updating a matching `μ` by pairing two distinct single vertices `u ≠ v`. -/
def Matching.pairSingles {α : Type*} [DecidableEq α] (μ : Matching α) {u v : α}
    (_huv : u ≠ v) (hu : μ.val u = u) (hv : μ.val v = v) : Matching α :=
  ⟨μ.val.trans (Equiv.swap u v), by
    intro x
    simp only [Equiv.trans_apply]
    by_cases hxu : μ.val x = u
    · have hx : x = u := by simpa [μ.prop x, hu] using congrArg μ.val hxu
      subst hx
      rw [hu, Equiv.swap_apply_left, hv, Equiv.swap_apply_right]
    · by_cases hxv : μ.val x = v
      · have hx : x = v := by simpa [μ.prop x, hv] using congrArg μ.val hxv
        subst hx
        rw [hv, Equiv.swap_apply_right, hu, Equiv.swap_apply_left]
      · rw [Equiv.swap_apply_of_ne_of_ne hxu hxv, Equiv.swap_apply_of_ne_of_ne
          (fun h ↦ hxu (by simpa [μ.prop x, hu] using congrArg μ.val h))
          (fun h ↦ hxv (by simpa [μ.prop x, hv] using congrArg μ.val h)), μ.prop x]⟩

@[simp] theorem Matching.pairSingles_left {α : Type*} [DecidableEq α]
    (μ : Matching α) {u v : α} (huv : u ≠ v) (hu : μ.val u = u) (hv : μ.val v = v) :
    (μ.pairSingles huv hu hv).val u = v := by
  simp [Matching.pairSingles, hu]

@[simp] theorem Matching.pairSingles_right {α : Type*} [DecidableEq α]
    (μ : Matching α) {u v : α} (huv : u ≠ v) (hu : μ.val u = u) (hv : μ.val v = v) :
    (μ.pairSingles huv hu hv).val v = u := by
  simp [Matching.pairSingles, hv]

theorem Matching.pairSingles_of_ne {α : Type*} [DecidableEq α] (μ : Matching α) {u v x : α}
    (huv : u ≠ v) (hu : μ.val u = u) (hv : μ.val v = v) (hxu : x ≠ u) (hxv : x ≠ v) :
    (μ.pairSingles huv hu hv).val x = μ.val x := by
  simp only [Matching.pairSingles, Equiv.trans_apply]
  exact Equiv.swap_apply_of_ne_of_ne
    (fun h ↦ hxu (by simpa [μ.prop x, hu] using congrArg μ.val h))
    (fun h ↦ hxv (by simpa [μ.prop x, hv] using congrArg μ.val h))

/-- Number of matched (non-fixed) agents in a matching `μ`. -/
def Matching.matchedCard {α : Type*} [Fintype α] [DecidableEq α] (μ : Matching α) : ℕ :=
  (Finset.univ.filter (fun x : α ↦ μ.val x ≠ x)).card

theorem Matching.matchedCard_lt_pairSingles {α : Type*} [Fintype α] [DecidableEq α]
    (μ : Matching α) {u v : α} (huv : u ≠ v) (hu : μ.val u = u) (hv : μ.val v = v) :
    μ.matchedCard < (μ.pairSingles huv hu hv).matchedCard := by
  unfold Matching.matchedCard
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨u, by simp [Matching.pairSingles_left, huv.symm], by simp [hu]⟩
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rwa [Matching.pairSingles_of_ne μ huv hu hv
      (fun h ↦ hx (by rw [h]; exact hu)) (fun h ↦ hx (by rw [h]; exact hv))]

/-- On any finite acceptability graph `G`, if every neighbor has positive rank and every single
agent `i` has `rank i i ≤ 2 * k`, then a $k$-stable matching exists. -/
theorem exists_isKStable_of_self_rank_le {α : Type*} [Finite α]
    (G : SimpleGraph α) (rank : α → α → ℕ) (k : ℕ)
    (hpos : ∀ i j, G.Adj i j → 1 ≤ rank i j)
    (hself : ∀ i, rank i i ≤ 2 * k) :
    ∃ μ : Matching α, IsKStable G rank k μ := by
  classical
  cases nonempty_fintype α
  let Good : Finset (Matching α) :=
    Finset.univ.filter (fun μ : Matching α ↦
      IsAcceptable G μ ∧ ∀ i, μ.val i ≠ i → rank i (μ.val i) ≤ k)
  have hGood_ne : Good.Nonempty :=
    ⟨emptyMatching α, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      isAcceptable_emptyMatching G, fun _ hi ↦ (hi rfl).elim⟩⟩
  obtain ⟨μ, hμ_mem, hμ_max⟩ := Good.exists_max_image Matching.matchedCard hGood_ne
  rcases (Finset.mem_filter.mp hμ_mem).2 with ⟨hacc, hband⟩
  refine ⟨μ, hacc, fun i j ⟨hadj, _, hi, hj⟩ ↦ ?_⟩
  have hij : i ≠ j := G.ne_of_adj hadj
  have hpos_ij := hpos i j hadj
  have hpos_ji := hpos j i hadj.symm
  have hui : μ.val i = i := by by_contra hni; have := hband i hni; omega
  have huj : μ.val j = j := by by_contra hnj; have := hband j hnj; omega
  have hsi := hself i
  have hsj := hself j
  have hri : rank i j ≤ k := by rw [hui] at hi; omega
  have hrj : rank j i ≤ k := by rw [huj] at hj; omega
  let μ' := μ.pairSingles hij hui huj
  have hμ'_mem : μ' ∈ Good := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x ↦ ?_, fun x hx ↦ ?_⟩
    · by_cases hxi : x = i
      · subst hxi; exact Or.inr (by simpa [μ'] using hadj)
      · by_cases hxj : x = j
        · subst hxj; exact Or.inr (by simpa [μ'] using hadj.symm)
        · rw [Matching.pairSingles_of_ne μ hij hui huj hxi hxj]; exact hacc x
    · by_cases hxi : x = i
      · subst hxi; simpa [μ'] using hri
      · by_cases hxj : x = j
        · subst hxj; simpa [μ'] using hrj
        · rw [Matching.pairSingles_of_ne μ hij hui huj hxi hxj] at hx ⊢; exact hband x hx
  exact not_lt_of_ge (hμ_max μ' hμ'_mem) (μ.matchedCard_lt_pairSingles hij hui huj)

/-- Fanelli–Moscardelli Theorem 1: for every `1 ≤ n`, `stabilityThreshold n ≤ (n + 1) / 2`
($\lceil n / 2 \rceil$). -/
theorem stabilityThreshold_le_ceil_half {n : ℕ} (hn : 1 ≤ n) :
    stabilityThreshold n ≤ (n + 1) / 2 := by
  apply stabilityThreshold_le (by omega)
  intro p
  apply exists_isKStable_of_self_rank_le ⊤ p.partnerRank ((n + 1) / 2)
  · intro i j _; exact p.partnerRank_pos i j
  · intro i; rw [p.partnerRank_self]; omega

/-- Three agents have stability threshold `2`. -/
theorem stabilityThreshold_three : stabilityThreshold 3 = 2 := by
  apply Nat.le_antisymm
  · exact stabilityThreshold_le_ceil_half (by decide)
  · exact le_stabilityThreshold_of_witness CompleteProfile.cyclicThree (fun μ ↦ by
      rw [isKStable_one]
      exact CompleteProfile.not_isStable_cyclicThree μ)

/-- Four agents have stability threshold `2`. -/
theorem stabilityThreshold_four : stabilityThreshold 4 = 2 := by
  apply Nat.le_antisymm
  · exact stabilityThreshold_le_ceil_half (by decide)
  · simpa [stabilityThreshold_three] using stabilityThreshold_mono (by decide : 3 ≤ 4)

/-- Five-agent complete preference profile admitting no $2$-stable matching. -/
def CompleteProfile.fiveWitness : CompleteProfile 5 where
  rank := ![
    ⟨![4, 0, 1, 2, 3], ![1, 2, 3, 4, 0], by decide, by decide⟩,
    ⟨![0, 4, 2, 1, 3], ![0, 3, 2, 4, 1], by decide, by decide⟩,
    ⟨![3, 1, 4, 0, 2], ![3, 1, 4, 0, 2], by decide, by decide⟩,
    ⟨![1, 3, 2, 4, 0], ![4, 0, 2, 1, 3], by decide, by decide⟩,
    ⟨![3, 1, 0, 2, 4], ![2, 1, 3, 0, 4], by decide, by decide⟩
  ]
  self_last := by decide

/-- No matching on five agents is $2$-stable for `CompleteProfile.fiveWitness`. -/
theorem CompleteProfile.not_isTwoStable_fiveWitness :
    ∀ μ : Matching (Fin 5), ¬ IsKStable ⊤ CompleteProfile.fiveWitness.partnerRank 2 μ := by
  unfold IsKStable IsAcceptable IsKBlockingPair
  decide

/-- Five agents have stability threshold `3`. -/
theorem stabilityThreshold_five : stabilityThreshold 5 = 3 := by
  apply Nat.le_antisymm
  · exact stabilityThreshold_le_ceil_half (by decide)
  · exact le_stabilityThreshold_of_witness CompleteProfile.fiveWitness
      CompleteProfile.not_isTwoStable_fiveWitness

/-- Six agents have stability threshold `3`. -/
theorem stabilityThreshold_six : stabilityThreshold 6 = 3 := by
  apply Nat.le_antisymm
  · exact stabilityThreshold_le_ceil_half (by decide)
  · simpa [stabilityThreshold_five] using stabilityThreshold_mono (by decide : 5 ≤ 6)

end Roommates
