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
# Stanley's symmetric chain conjecture for Young's lattice

Young's lattice $L(m, n)$ is the poset of integer partitions with at most $m$ parts, each of size
at most $n$, ordered by inclusion of Young diagrams. Stanley conjectured that $L(m, n)$ has a
symmetric chain decomposition: a partition into saturated chains that are symmetric about the
middle rank. Explicit decompositions are known when $\min(m, n)$ is small. The general question
remains open.

*References:*
* [Sta80] Stanley, R. P. (1980). "Weyl groups, the hard Lefschetz theorem, and the Sperner
  property." *SIAM J. Algebraic Discrete Methods* 1, pp. 168--184.
* [West](https://www.dwest.web.illinois.edu/openp/index.html), *$L(m,n)$*
* [Wen24] Wen, X. (2024). "A symmetric chain decomposition of $L(5, n)$."
  *Enumer. Comb. Appl.* 4, S2R5.
* [Wen26] Wen, X. (2026). "A symmetric chain decomposition of $L(6, n)$."
  [arXiv:2604.23042](https://arxiv.org/abs/2604.23042)
* [Dor26] Dorward, R. (2026). "On the number of symmetric chain decompositions of the minuscule
  lattices $L(m, n)$ and $M(n)$." [arXiv:2606.15891](https://arxiv.org/abs/2606.15891)
-/

@[expose] public section

open Finset

namespace StanleyYoungLatticeSymmetricChains

/-- An element of Young's lattice $L(m, n)$, recorded as a weakly increasing $m$-tuple of parts
in $\{0, \ldots, n\}$. Trailing zeros pad a partition with fewer than $m$ parts. -/
abbrev YoungLattice (m n : ℕ) :=
  { f : Fin m → Fin (n + 1) // Monotone f }

instance (m n : ℕ) : DecidablePred fun f : Fin m → Fin (n + 1) => Monotone f := fun f =>
  decidable_of_iff (∀ a b : Fin m, a ≤ b → f a ≤ f b)
    ⟨fun h _ _ hab => h _ _ hab, fun h _ _ hab => h hab⟩

instance (m n : ℕ) : Fintype (YoungLattice m n) :=
  inferInstance

instance (m n : ℕ) : DecidableEq (YoungLattice m n) :=
  inferInstance

/-- The rank of a partition is the number of boxes in its Young diagram. -/
def rank {m n : ℕ} (x : YoungLattice m n) : ℕ :=
  ∑ i, (x.1 i : ℕ)

/-- The empty partition, of rank $0$. -/
def bot (m n : ℕ) : YoungLattice m n :=
  ⟨fun _ => 0, monotone_const⟩

/-- The full $m \times n$ rectangle, of rank $mn$. -/
def top (m n : ℕ) : YoungLattice m n :=
  ⟨fun _ => Fin.last n, monotone_const⟩

/-- A finite chain is saturated when every covering step inside the chain is a cover of the
ambient poset. -/
def IsSaturatedChain {α : Type*} [PartialOrder α] (C : Finset α) : Prop :=
  C.Nonempty ∧ IsChain (· ≤ ·) (C : Set α) ∧
    ∀ ⦃x y⦄, x ∈ C → y ∈ C → x < y →
      (∀ z ∈ C, ¬ (x < z ∧ z < y)) → x ⋖ y

/-- A saturated chain of $L(m, n)$ is symmetric when the ranks of its least and greatest elements
sum to $mn$. -/
def IsSymmetricChain (m n : ℕ) (C : Finset (YoungLattice m n)) : Prop :=
  IsSaturatedChain C ∧
    ∃ x ∈ C, ∃ y ∈ C,
      (∀ z ∈ C, x ≤ z) ∧ (∀ z ∈ C, z ≤ y) ∧ rank x + rank y = m * n

/-- A symmetric chain decomposition is a partition into saturated symmetric chains. -/
def IsSymmetricChainDecomposition (m n : ℕ)
    (𝒟 : Finset (Finset (YoungLattice m n))) : Prop :=
  (∀ C ∈ 𝒟, IsSymmetricChain m n C) ∧
    ∀ x : YoungLattice m n, ∃! C, C ∈ 𝒟 ∧ x ∈ C

@[category API, AMS 6]
lemma rank_le_of_le {m n : ℕ} {x y : YoungLattice m n} (h : x ≤ y) : rank x ≤ rank y :=
  sum_le_sum fun i _ => h i

@[category API, AMS 6]
lemma rank_lt_of_lt {m n : ℕ} {x y : YoungLattice m n} (h : x < y) : rank x < rank y := by
  have hle : x ≤ y := h.le
  have hne : x ≠ y := h.ne
  have : ∃ i, x.1 i < y.1 i := by
    by_contra hnone
    push Not at hnone
    apply hne
    apply Subtype.ext
    funext i
    exact le_antisymm (hle i) (hnone i)
  obtain ⟨i, hi⟩ := this
  refine sum_lt_sum (fun j _ => hle j) ⟨i, mem_univ i, hi⟩

@[category API, AMS 6]
lemma rank_bot (m n : ℕ) : rank (bot m n) = 0 := by
  simp [rank, bot]

@[category API, AMS 6]
lemma rank_top (m n : ℕ) : rank (top m n) = m * n := by
  simp [rank, top, Fin.val_last]

@[category API, AMS 6]
lemma bot_le {m n : ℕ} (x : YoungLattice m n) : bot m n ≤ x :=
  fun _ => Fin.zero_le _

@[category API, AMS 6]
lemma le_top {m n : ℕ} (x : YoungLattice m n) : x ≤ top m n :=
  fun _ => Fin.le_last _

/-- The empty partition has rank $0$. -/
@[category API, AMS 6]
theorem rank_bot_eq_zero (m n : ℕ) : rank (bot m n) = 0 :=
  rank_bot m n

/-- The full rectangle has rank $mn$. -/
@[category API, AMS 6]
theorem rank_top_eq_mul (m n : ℕ) : rank (top m n) = m * n :=
  rank_top m n

/-- A strict increase in $L(m, n)$ strictly increases rank. -/
@[category API, AMS 6]
theorem rank_strictMono {m n : ℕ} {x y : YoungLattice m n} (h : x < y) :
    rank x < rank y :=
  rank_lt_of_lt h

def oneChainElem (n : ℕ) (k : Fin (n + 1)) : YoungLattice 1 n :=
  ⟨fun _ => k, monotone_const⟩

@[category API, AMS 6]
lemma youngLattice_one_eq (n : ℕ) (x : YoungLattice 1 n) :
    x = oneChainElem n (x.1 0) := by
  apply Subtype.ext
  funext i
  fin_cases i
  rfl

@[category API, AMS 6]
lemma rank_oneChainElem (n : ℕ) (k : Fin (n + 1)) : rank (oneChainElem n k) = k := by
  simp [rank, oneChainElem]

@[category API, AMS 6]
lemma le_one_iff {n : ℕ} {x y : YoungLattice 1 n} : x ≤ y ↔ (x.1 0 : ℕ) ≤ y.1 0 := by
  constructor
  · intro h
    exact h 0
  · intro h i
    fin_cases i
    exact h

@[category API, AMS 6]
lemma lt_one_iff {n : ℕ} {x y : YoungLattice 1 n} : x < y ↔ (x.1 0 : ℕ) < y.1 0 := by
  rw [lt_iff_le_and_ne, le_one_iff]
  constructor
  · intro h
    refine lt_of_le_of_ne h.1 ?_
    intro heq
    apply h.2
    exact (youngLattice_one_eq n x).trans <|
      (congrArg (oneChainElem n) (Fin.ext heq)).trans (youngLattice_one_eq n y).symm
  · intro h
    refine ⟨h.le, ?_⟩
    intro heq
    exact h.ne (congrArg (fun z : YoungLattice 1 n => (z.1 0 : ℕ)) heq)

@[category API, AMS 6]
lemma le_total_one {n : ℕ} (x y : YoungLattice 1 n) : x ≤ y ∨ y ≤ x := by
  rcases le_total (x.1 0 : ℕ) (y.1 0) with h | h
  · exact Or.inl ((le_one_iff).2 h)
  · exact Or.inr ((le_one_iff).2 h)

@[category API, AMS 6]
lemma covBy_one_iff {n : ℕ} {x y : YoungLattice 1 n} :
    x ⋖ y ↔ (x.1 0 : ℕ) + 1 = y.1 0 := by
  constructor
  · intro h
    have hlt : (x.1 0 : ℕ) < y.1 0 := (lt_one_iff).1 h.lt
    by_contra hne
    have hgap : (x.1 0 : ℕ) + 1 < y.1 0 :=
      Nat.lt_of_le_of_ne (Nat.succ_le_of_lt hlt) hne
    let z := oneChainElem n ⟨(x.1 0 : ℕ) + 1, lt_trans hgap (y.1 0).isLt⟩
    have hxz : x < z := (lt_one_iff).2 (by simp [z, oneChainElem])
    have hzy : z < y := (lt_one_iff).2 (by simp [z, oneChainElem]; exact hgap)
    exact h.2 hxz hzy
  · intro h
    refine ⟨(lt_one_iff).2 (by omega), ?_⟩
    intro z hxz hzy
    have hx : (x.1 0 : ℕ) < z.1 0 := (lt_one_iff).1 hxz
    have hy : (z.1 0 : ℕ) < y.1 0 := (lt_one_iff).1 hzy
    omega

/-- Young's lattice $L(1, n)$ is a chain of $n+1$ elements. -/
@[category API, AMS 6]
theorem card_youngLattice_one (n : ℕ) : Fintype.card (YoungLattice 1 n) = n + 1 := by
  refine (Fintype.card_congr (α := YoungLattice 1 n) (β := Fin (n + 1)) ?_).trans
    (Fintype.card_fin (n + 1))
  exact
    { toFun := fun x => x.1 0
      invFun := oneChainElem n
      left_inv := fun x => (youngLattice_one_eq n x).symm
      right_inv := fun _ => rfl }

/-- The single chain consisting of all of $L(1, n)$ is a symmetric chain decomposition. -/
@[category API, AMS 6]
theorem isSymmetricChainDecomposition_one (n : ℕ) :
    IsSymmetricChainDecomposition 1 n {univ} := by
  constructor
  · intro C hC
    simp only [mem_singleton] at hC
    subst hC
    refine ⟨⟨⟨bot 1 n, mem_univ _⟩, ?_, ?_⟩, bot 1 n, mem_univ _, top 1 n, mem_univ _,
      fun z _ => bot_le z, fun z _ => le_top z, ?_⟩
    · intro x _ y _ _
      exact le_total_one x y
    · intro x y _ _ hxy hbetween
      have hx : x.1 0 < y.1 0 := (lt_one_iff).1 hxy
      have hsucc : (x.1 0 : ℕ) + 1 = y.1 0 := by
        by_contra hne
        have hgap : (x.1 0 : ℕ) + 1 < y.1 0 :=
          Nat.lt_of_le_of_ne (Nat.succ_le_of_lt hx) hne
        let z := oneChainElem n ⟨(x.1 0 : ℕ) + 1, lt_trans hgap (y.1 0).isLt⟩
        exact hbetween z (mem_univ _) ⟨(lt_one_iff).2 (by simp [z, oneChainElem]),
          (lt_one_iff).2 (by simp [z, oneChainElem]; exact hgap)⟩
      exact (covBy_one_iff).2 hsucc
    · simp [rank_bot, rank_top]
  · intro x
    refine ⟨univ, ⟨mem_singleton_self _, mem_univ x⟩, ?_⟩
    intro C hC
    exact mem_singleton.1 hC.1

/--
Does Young's lattice $L(m, n)$ have a symmetric chain decomposition for every $m$ and $n$?
-/
@[category research open, question, AMS 6]
theorem stanley_young_lattice_symmetric_chains :
    ∀ m n : ℕ, ∃ 𝒟 : Finset (Finset (YoungLattice m n)),
      IsSymmetricChainDecomposition m n 𝒟 := by
  sorry

end StanleyYoungLatticeSymmetricChains
