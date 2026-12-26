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
# Erdős Problem 272

*References:*
- [erdosproblems.com/272](https://www.erdosproblems.com/272)
- [Sz99] T. Szabó, *Intersection properties of subsets of integers*, European J. Combin. 20 (1999), 429–444.
- [Ya26] Z. Yang, *Exact values and exact upper bounds for families of integers with arithmetic progression intersections (Erdős Problem #272)*, arXiv:2607.23004 (2026).
-/

@[expose] public section

open Filter Asymptotics Finset

namespace Erdos272

/-- Let $N \in\mathbb{N}$. We say that $\{A_1, ..., A_t\}\subseteq
\mathcal{P}(\{1, \dots, N\})$ is an arithmetic intersection set if
$A_i \cap A_j$ is a non-empty arithmetic progression for each $i \neq j$.
-/
def IsArithInterSet (N : ℕ) (A : Finset (Finset ℕ)) : Prop :=
  A ⊆ (Finset.Icc 1 N).powerset ∧
    (SetLike.coe A).Pairwise fun S T ↦ ∃ l > 0, (SetLike.coe (S ∩ T)).IsAPOfLength l

/-- For each $N > 0$, let $t$ be the largest size of an arithmetic
intersection set. -/
noncomputable def maxArithInterCard (N : ℕ) : ℕ :=
  sSup {#A | (A : _) (_ : IsArithInterSet N A)}

def erdos_272.answer : ℕ → ℕ := sorry

/--
Let $N\geq 1$. What is the largest $t$ such that there are
$A_1,\ldots,A_t\subseteq \{1,\ldots,N\}$ with $A_i\cap A_j$ a non-empty
arithmetic progression for all $i\neq j$?
-/
@[category research open, question value, AMS 5]
theorem erdos_272 :
    ∀ N ≥ 1, maxArithInterCard N = erdos_272.answer N := by
  sorry

/--
Simonovits and Sós have shown that $t\ll N^2$.
-/
@[category research solved, AMS 5]
theorem erdos_272.variants.isBigO_sq :
    (fun N ↦ (maxArithInterCard N : ℝ)) =O[atTop] fun N ↦ (N : ℝ) ^ 2 := by
  sorry

/-- Szabo showed that the maximal $t$ is equal to
$$
  \frac{N^2}{2} + O(N^{5/3}\log^3N).
$$
-/
@[category research solved, AMS 5]
theorem erdos_272.variants.szabo :
    (fun N ↦ (maxArithInterCard N - N ^ 2 / 2 : ℝ)) =O[atTop]
      fun N : ℕ ↦ N ^ ((5 : ℝ) /  3) * (Real.log N) ^ 3 := by
  sorry

/-- Szabo asks whether the maximal $t$ is given by
$$
  \frac{N^2}{2} + O(N)
$$
-/
@[category research open, AMS 5]
theorem erdos_272.variants.szabo_strong :
    (fun N ↦ (maxArithInterCard N - N ^ 2 / 2 : ℝ)) =O[atTop] fun N : ℕ ↦ (N : ℝ) := by
  sorry

/-- Szabó's explicit construction value $B(N) = \binom{N}{2} + 1 + \lfloor (N - 1) / 4 \rfloor$. -/
def szaboBound (N : ℕ) : ℕ := N.choose 2 + 1 + (N - 1) / 4

/-- Yang's Conjecture 1.3 [Ya26]: for every $N \ge 1$, the maximum size of an arithmetic
intersection family on $\{1, \dots, N\}$ equals
$B(N) = \binom{N}{2} + 1 + \lfloor (N - 1) / 4 \rfloor$.
Szabó [Sz99, §5] gives a construction showing that this value is a lower bound, and asks for the
exact value in [Sz99, §6]. Yang [Ya26] proves that $B(N)$ is the exact maximum over starred
families (those whose members share a common element) for every $N$, and that equality holds
unconditionally for $N \le 12$. -/
@[category research open, AMS 5]
theorem erdos_272.variants.szabo_exact :
    ∀ N ≥ 1, maxArithInterCard N = szaboBound N := by
  sorry

@[category API, AMS 5]
private lemma isArithInterSet_bddAbove (N : ℕ) :
    BddAbove {#A | (A : _) (_ : IsArithInterSet N A)} := by
  refine ⟨((Finset.Icc 1 N).powerset).card, ?_⟩
  rintro _ ⟨A, hA, rfl⟩
  exact Finset.card_le_card hA.1

/-- Any finite set of natural numbers of cardinality $1$ or $2$ is a non-empty arithmetic
progression. -/
@[category API, AMS 5]
lemma isAPOfLength_of_card_one_or_two {I : Finset ℕ} (h1 : 1 ≤ I.card) (h2 : I.card ≤ 2) :
    ∃ l > 0, (SetLike.coe I).IsAPOfLength l := by
  have hcases : I.card = 1 ∨ I.card = 2 := by omega
  rcases hcases with hc1 | hc2
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hc1
    exact ⟨1, zero_lt_one, by simp⟩
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hc2
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact ⟨2, by norm_num, by simpa using Nat.isAPOfLength_pair hlt⟩
    · refine ⟨2, by norm_num, ?_⟩
      rw [Finset.pair_comm]
      simpa using Nat.isAPOfLength_pair hgt

/-- Elementary starred lower bound: for every $N \ge 1$, the family of all subsets of
$\{1, \dots, N\}$ containing $1$ of cardinality at most $3$ has size $\binom{N}{2} + 1$ and
pairwise intersections of size $1$ or $2$, giving $\binom{N}{2} + 1 \le t(N)$. -/
@[category API, AMS 5]
theorem choose_two_add_one_le_maxArithInterCard {N : ℕ} (hN : 1 ≤ N) :
    N.choose 2 + 1 ≤ maxArithInterCard N := by
  classical
  let U : Finset ℕ := Finset.Icc 2 N
  have hUcard : U.card = N - 1 := by
    rw [Nat.card_Icc]
    omega
  let B₀ : Finset (Finset ℕ) := ({∅} ∪ U.powersetCard 1) ∪ U.powersetCard 2
  have hnot1 : ∀ {X : Finset ℕ}, X ∈ B₀ → 1 ∉ X := by
    intro X hX h1X
    simp only [B₀, mem_union, mem_singleton, mem_powersetCard] at hX
    rcases hX with (rfl | ⟨hXU, _⟩) | ⟨hXU, _⟩
    · simp at h1X
    · have := mem_Icc.mp (hXU h1X); omega
    · have := mem_Icc.mp (hXU h1X); omega
  have hcard_le2 : ∀ {X : Finset ℕ}, X ∈ B₀ → X.card ≤ 2 := by
    intro X hX
    simp only [B₀, mem_union, mem_singleton, mem_powersetCard] at hX
    rcases hX with (rfl | ⟨_, hc⟩) | ⟨_, hc⟩
    · simp
    · omega
    · omega
  have hd01 : Disjoint ({∅} : Finset (Finset ℕ)) (U.powersetCard 1) := by
    rw [Finset.disjoint_left]
    intro X hX0 hX1
    rw [mem_singleton] at hX0; subst hX0
    have := (mem_powersetCard.mp hX1).2; simp at this
  have hd012 : Disjoint ({∅} ∪ U.powersetCard 1) (U.powersetCard 2) := by
    rw [Finset.disjoint_left]
    intro X hX01 hX2
    have hc2 := (mem_powersetCard.mp hX2).2
    simp only [mem_union, mem_singleton, mem_powersetCard] at hX01
    rcases hX01 with rfl | ⟨_, hc1⟩ <;> simp_all
  have hB0_card : B₀.card = N.choose 2 + 1 := by
    rw [show B₀ = ({∅} ∪ U.powersetCard 1) ∪ U.powersetCard 2 from rfl,
      card_union_of_disjoint hd012, card_union_of_disjoint hd01,
      card_singleton, card_powersetCard, card_powersetCard, hUcard, Nat.choose_one_right]
    have hN1 : (N - 1) + 1 = N := by omega
    have hchoose : N.choose 2 = (N - 1).choose 2 + (N - 1) := by
      conv_lhs => rw [← hN1, Nat.choose_succ_succ', Nat.choose_one_right]
      simp only [Nat.reduceAdd]
      omega
    omega
  let A : Finset (Finset ℕ) := B₀.image (insert 1)
  have hinj : Set.InjOn (insert 1) (B₀ : Set (Finset ℕ)) := by
    intro X hX Y hY hXY
    have h1 := congrArg (fun S : Finset ℕ ↦ S.erase 1) hXY
    simpa [Finset.erase_insert (hnot1 hX), Finset.erase_insert (hnot1 hY)] using h1
  have hAcard : A.card = N.choose 2 + 1 := by
    rw [Finset.card_image_of_injOn hinj, hB0_card]
  have hA : IsArithInterSet N A := by
    refine ⟨?_, ?_⟩
    · intro S hS
      obtain ⟨X, hX, rfl⟩ := mem_image.mp hS
      rw [mem_powerset]
      intro z hz
      rcases mem_insert.mp hz with rfl | hzX
      · exact mem_Icc.mpr ⟨le_rfl, hN⟩
      · simp only [B₀, mem_union, mem_singleton, mem_powersetCard] at hX
        rcases hX with (rfl | ⟨hXU, _⟩) | ⟨hXU, _⟩
        · simp at hzX
        · have := mem_Icc.mp (hXU hzX); exact mem_Icc.mpr ⟨by omega, this.2⟩
        · have := mem_Icc.mp (hXU hzX); exact mem_Icc.mpr ⟨by omega, this.2⟩
    · intro S hS T hT hne
      obtain ⟨X, hX, rfl⟩ := mem_image.mp hS
      obtain ⟨Y, hY, rfl⟩ := mem_image.mp hT
      have hXYne : X ≠ Y := fun h ↦ hne (h ▸ rfl)
      have hinter : insert 1 X ∩ insert 1 Y = insert 1 (X ∩ Y) := by
        ext z; simp; tauto
      rw [hinter]
      have h1notXY : 1 ∉ X ∩ Y := fun h ↦ hnot1 hX (mem_inter.mp h).1
      have hcard_inter : (insert 1 (X ∩ Y)).card = (X ∩ Y).card + 1 :=
        card_insert_of_notMem h1notXY
      have hXY_le1 : (X ∩ Y).card ≤ 1 := by
        by_contra hgt
        have h2 : 2 ≤ (X ∩ Y).card := by omega
        have hXeq : X ∩ Y = X := eq_of_subset_of_card_le inter_subset_left ((hcard_le2 hX).trans h2)
        have hYeq : X ∩ Y = Y := eq_of_subset_of_card_le inter_subset_right ((hcard_le2 hY).trans h2)
        exact hXYne (hXeq.symm.trans hYeq)
      exact isAPOfLength_of_card_one_or_two (by omega) (by omega)
  rw [← hAcard]
  exact le_csSup (isArithInterSet_bddAbove N) ⟨A, hA, rfl⟩

/-- Complementary-pair upper bound: no subset $S \subseteq \{1, \dots, N\}$ and its complement
$\{1, \dots, N\} \setminus S$ can both belong to an arithmetic intersection family, so
$t(N) \le 2^{N - 1}$ for all $N \ge 1$. -/
@[category API, AMS 5]
theorem maxArithInterCard_le_two_pow_pred {N : ℕ} (hN : 1 ≤ N) :
    maxArithInterCard N ≤ 2 ^ (N - 1) := by
  classical
  refine csSup_le ⟨0, ⟨∅, ⟨empty_subset _, by simp [Set.Pairwise]⟩, card_empty⟩⟩ ?_
  rintro _ ⟨A, hA, rfl⟩
  let Ω : Finset ℕ := Finset.Icc 1 N
  have h1Ω : 1 ∈ Ω := mem_Icc.mpr ⟨le_rfl, hN⟩
  let A₁ : Finset (Finset ℕ) := A.filter (1 ∈ ·)
  let A₀ : Finset (Finset ℕ) := A.filter (1 ∉ ·)
  have hsplit : A.card = A₁.card + A₀.card :=
    (Finset.card_filter_add_card_filter_not (1 ∈ ·)).symm
  let C₀ : Finset (Finset ℕ) := A₀.image (fun S ↦ Ω \ S)
  have hinj0 : Set.InjOn (fun S ↦ Ω \ S) (A₀ : Set (Finset ℕ)) := by
    intro S hS T hT hST
    have hSΩ : S ⊆ Ω := mem_powerset.mp (hA.1 (mem_filter.mp hS).1)
    have hTΩ : T ⊆ Ω := mem_powerset.mp (hA.1 (mem_filter.mp hT).1)
    calc S = Ω \ (Ω \ S) := (Finset.sdiff_sdiff_eq_self hSΩ).symm
      _ = Ω \ (Ω \ T) := by dsimp only at hST; rw [hST]
      _ = T := Finset.sdiff_sdiff_eq_self hTΩ
  have hC0_card : C₀.card = A₀.card := card_image_of_injOn hinj0
  have hdisj : Disjoint A₁ C₀ := by
    rw [Finset.disjoint_left]
    intro T hT1 hTC0
    obtain ⟨S, hS0, rfl⟩ := mem_image.mp hTC0
    have hTA : Ω \ S ∈ A := (mem_filter.mp hT1).1
    have hSA : S ∈ A := (mem_filter.mp hS0).1
    have h1notS : 1 ∉ S := (mem_filter.mp hS0).2
    have hne : S ≠ Ω \ S := by
      intro heq
      have : 1 ∈ S := by rw [heq]; exact mem_sdiff.mpr ⟨h1Ω, h1notS⟩
      exact h1notS this
    obtain ⟨l, hlpos, hap⟩ := hA.2 hSA hTA hne
    have hempty : S ∩ (Ω \ S) = ∅ := by ext x; simp
    rw [hempty, coe_empty] at hap
    exact Set.not_isAPOfLength_empty (by exact_mod_cast hlpos) hap
  let P₁ : Finset (Finset ℕ) := (Finset.Icc 2 N).powerset.image (insert 1)
  have hsub : A₁ ∪ C₀ ⊆ P₁ := by
    intro T hT
    have hTΩ_and_1 : T ⊆ Ω ∧ 1 ∈ T := by
      rcases mem_union.mp hT with hT1 | hTC0
      · exact ⟨mem_powerset.mp (hA.1 (mem_filter.mp hT1).1), (mem_filter.mp hT1).2⟩
      · obtain ⟨S, hS0, rfl⟩ := mem_image.mp hTC0
        exact ⟨sdiff_subset, mem_sdiff.mpr ⟨h1Ω, (mem_filter.mp hS0).2⟩⟩
    refine mem_image.mpr ⟨T.erase 1, ?_, insert_erase hTΩ_and_1.2⟩
    rw [mem_powerset]
    intro z hz
    have hzne : z ≠ 1 := ne_of_mem_erase hz
    have hzΩ : z ∈ Ω := hTΩ_and_1.1 (mem_of_mem_erase hz)
    have := mem_Icc.mp hzΩ
    exact mem_Icc.mpr ⟨by omega, this.2⟩
  have hIcc_card : (Finset.Icc 2 N).card = N - 1 := by
    rw [Nat.card_Icc]
    omega
  have hP1_card : P₁.card ≤ 2 ^ (N - 1) := by
    calc P₁.card ≤ (Finset.Icc 2 N).powerset.card := card_image_le
      _ = 2 ^ (Finset.Icc 2 N).card := card_powerset _
      _ = 2 ^ (N - 1) := by rw [hIcc_card]
  calc A.card = A₁.card + C₀.card := by rw [hsplit, hC0_card]
    _ = (A₁ ∪ C₀).card := (card_union_of_disjoint hdisj).symm
    _ ≤ P₁.card := card_le_card hsub
    _ ≤ 2 ^ (N - 1) := hP1_card

@[category test, AMS 5]
theorem maxArithInterCard_one : maxArithInterCard 1 = 1 := by
  have h1 := choose_two_add_one_le_maxArithInterCard (N := 1) le_rfl
  have h2 := maxArithInterCard_le_two_pow_pred (N := 1) le_rfl
  norm_num at h1 h2
  omega

@[category test, AMS 5]
theorem maxArithInterCard_two : maxArithInterCard 2 = 2 := by
  have h1 := choose_two_add_one_le_maxArithInterCard (N := 2) (by norm_num)
  have h2 := maxArithInterCard_le_two_pow_pred (N := 2) (by norm_num)
  norm_num at h1 h2
  omega

@[category test, AMS 5]
theorem maxArithInterCard_three : maxArithInterCard 3 = 4 := by
  have h1 := choose_two_add_one_le_maxArithInterCard (N := 3) (by norm_num)
  have h2 := maxArithInterCard_le_two_pow_pred (N := 3) (by norm_num)
  norm_num at h1 h2
  omega

end Erdos272
