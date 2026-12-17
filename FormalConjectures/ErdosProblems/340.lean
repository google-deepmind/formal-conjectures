/-
Copyright 2025 The Formal Conjectures Authors.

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
meta import FormalConjecturesForMathlib.Combinatorics.Basic

/-!
# Erdős Problem 340

*Reference:* [erdosproblems.com/340](https://www.erdosproblems.com/340)
-/

@[expose] public section

open Filter Finset
open scoped Real Pointwise

namespace Erdos340

@[category test, AMS 5]
theorem greedySidon_go_singleton_two : (greedySidon.go {1} (by simp [IsSidon]) 2).val = 2 := by
  norm_num [greedySidon, greedySidon.aux, greedySidon.go, Nat.find_eq_iff, IsSidon]
  lia

@[category test, AMS 5]
theorem greedySidon_go_pair_three : (greedySidon.go {1, 2} (by simp [IsSidon]) 3).val = 4 := by
  norm_num [greedySidon, greedySidon.aux, greedySidon.go, Nat.find_eq_iff, IsSidon]
  lia

@[category test, AMS 5]
theorem greedySidon_zero : greedySidon 0 = 1 := rfl

@[category test, AMS 5]
theorem greedySidon_one : greedySidon 1 = 2 := by
  simp [greedySidon, greedySidon.aux, greedySidon.go]
  norm_num [Nat.find_eq_iff, IsSidon]
  lia

@[category test, AMS 5]
theorem greedySidon_two : greedySidon 2 = 4 := by
  decide +native

@[category test, AMS 5]
theorem greedySidon_three : greedySidon 3 = 8 := by
  decide +native
@[category test, AMS 5]
theorem greedySidon_four : greedySidon 4 = 13 := by
  decide +native

@[category test, AMS 5]
theorem greedySidon_five : greedySidon 5 = 21 := by
  decide +native

@[category test, AMS 5]
theorem greedySidon_ten : greedySidon 10 = 97 := by
  decide +native

/--
Let $A = \{1, 2, 4, 8, 13, 21, 31, 45, 66, 81, 97, \ldots\}$ be the greedy Sidon sequence:
we begin with $1$ and iteratively include the next smallest integer that preserves the
Sidon property (i.e. there are no non-trivial solutions to $a + b = c + d$). What is the
order of growth of $A$? Is it true that $|A \cap \{1, \ldots, N\}| \gg N^{1/2 - \varepsilon}$
for all $\varepsilon > 0$ and large $N$?
-/
@[category research open, AMS 5]
theorem erdos_340 (ε : ℝ) (hε : ε > 0) :
    (fun n : ℕ ↦ √n / n ^ ε) =O[atTop]
      fun n : ℕ ↦ ((Set.range greedySidon ∩ Set.Icc 1 n).ncard : ℝ) := by
  sorry

def erdos_340.variants.isTheta.answer : ℕ → ℝ := sorry

/--
What is the order of growth of $A$?
Here we ask for the order of the counting function $|A \cap \{1, \ldots, N\}|$.
-/
@[category research open, question value, AMS 5]
theorem erdos_340.variants.isTheta :
    (fun n : ℕ ↦ ((Set.range greedySidon ∩ Set.Icc 1 n).ncard : ℝ)) =Θ[atTop]
      erdos_340.variants.isTheta.answer := by
  sorry

/--
It is trivial that this sequence grows at least like $\gg N^{1/3}$.
-/
@[category textbook, AMS 5]
theorem erdos_340.variants.third (ε : ℝ) (hε : ε > 0) :
    (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / 3)) =O[atTop]
      fun n : ℕ ↦ ((Set.range greedySidon ∩ Set.Icc 1 n).ncard : ℝ) := by
  have _ := hε
  have haux_ne : ∀ k : ℕ, (greedySidon.aux k).1.1.Nonempty := fun k ↦ by
    cases k with
    | zero => simp [greedySidon.aux]
    | succ k => simp [greedySidon.aux]
  have haux_spec : ∀ k : ℕ,
      (∀ x ∈ (greedySidon.aux k).1.1, x ∈ Set.range greedySidon ∧ 1 ≤ x ∧ x ≤ greedySidon k) ∧
      greedySidon k ∈ (greedySidon.aux k).1.1 ∧
      1 ≤ greedySidon k := fun k ↦ by
    induction k with
    | zero =>
      refine ⟨?_, ?_, ?_⟩
      · intro x hx
        simp [greedySidon.aux] at hx
        subst hx
        exact ⟨⟨0, greedySidon_zero⟩, le_rfl, le_rfl⟩
      · simp [greedySidon, greedySidon.aux]
      · simp [greedySidon, greedySidon.aux]
    | succ k ih =>
      rcases ih with ⟨ih_mem, ih_self, ih_pos⟩
      have hne : (greedySidon.aux k).1.1.Nonempty := haux_ne k
      have hmax : (greedySidon.aux k).1.1.max' hne = greedySidon k := by
        apply le_antisymm
        · exact (Finset.max'_le_iff _ hne).2 fun x hx ↦ (ih_mem x hx).2.2
        · exact Finset.le_max' _ _ ih_self
      have hlt : greedySidon k < greedySidon (k + 1) := by
        have hge := (greedySidon.go (greedySidon.aux k).1.1 (greedySidon.aux k).1.2
          ((greedySidon.aux k).1.1.max' hne + 1)).2.1
        have hval : greedySidon (k + 1) =
            (greedySidon.go (greedySidon.aux k).1.1 (greedySidon.aux k).1.2
              ((greedySidon.aux k).1.1.max' hne + 1)).1 := by
          dsimp only [greedySidon, greedySidon.aux]
          rw [dif_pos hne]
        omega
      have hset : (greedySidon.aux (k + 1)).1.1 =
          (greedySidon.aux k).1.1 ∪ {greedySidon (k + 1)} := by
        simp only [greedySidon, greedySidon.aux]
      refine ⟨?_, ?_, by omega⟩
      · intro x hx
        rw [hset, Finset.mem_union, Finset.mem_singleton] at hx
        rcases hx with hx | rfl
        · rcases ih_mem x hx with ⟨hr, h1, hle⟩
          exact ⟨hr, h1, hle.trans hlt.le⟩
        · exact ⟨⟨k + 1, rfl⟩, by omega, le_rfl⟩
      · rw [hset]
        exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
  have haux_max : ∀ k : ℕ, (greedySidon.aux k).1.1.max' (haux_ne k) = greedySidon k := fun k ↦ by
    have ⟨hmem, hself, _⟩ := haux_spec k
    exact le_antisymm ((Finset.max'_le_iff _ _).2 fun x hx ↦ (hmem x hx).2.2)
      (Finset.le_max' _ _ hself)
  have hlt_succ : ∀ k : ℕ, greedySidon k < greedySidon (k + 1) := fun k ↦ by
    have hne := haux_ne k
    have hmax := haux_max k
    have hge := (greedySidon.go (greedySidon.aux k).1.1 (greedySidon.aux k).1.2
      ((greedySidon.aux k).1.1.max' hne + 1)).2.1
    have hval : greedySidon (k + 1) =
        (greedySidon.go (greedySidon.aux k).1.1 (greedySidon.aux k).1.2
          ((greedySidon.aux k).1.1.max' hne + 1)).1 := by
      dsimp only [greedySidon, greedySidon.aux]
      rw [dif_pos hne]
    omega
  have hstrict : StrictMono greedySidon := strictMono_nat_of_lt_succ hlt_succ
  have hbetween : ∀ {k m : ℕ}, greedySidon k < m → m < greedySidon (k + 1) →
      ∃ a ∈ (greedySidon.aux k).1.1, ∃ b ∈ (greedySidon.aux k).1.1,
        ∃ c ∈ (greedySidon.aux k).1.1, m + a = b + c := by
    intro k m hlo hhi
    have hne := haux_ne k
    have hmax := haux_max k
    have hspec := (haux_spec k).1
    have hm_not : m ∉ (greedySidon.aux k).1.1 := fun hm ↦
      not_le_of_gt hlo (hspec m hm).2.2
    have hnot_sidon : ¬ IsSidon (((greedySidon.aux k).1.1 : Set ℕ) ∪ {m}) := by
      simp only [greedySidon, greedySidon.aux, dif_pos hne, greedySidon.go] at hhi
      have hmin := Nat.find_min _ hhi
      intro hS
      apply hmin
      refine ⟨?_, hm_not, ?_⟩
      · omega
      · simpa [Finset.coe_union, Finset.coe_singleton] using hS
    rw [Set.IsSidon.insert (greedySidon.aux k).1.2] at hnot_sidon
    have hnot_all : ¬ ∀ a ∈ ((greedySidon.aux k).1.1 : Set ℕ),
        ∀ b ∈ ((greedySidon.aux k).1.1 : Set ℕ),
          m + m ≠ a + b ∧ ∀ c ∈ ((greedySidon.aux k).1.1 : Set ℕ), m + a ≠ b + c :=
      fun h ↦ hnot_sidon (.inr h)
    push Not at hnot_all
    rcases hnot_all with ⟨a, ha, b, hb, hcase⟩
    have ha' := (hspec a ha).2.2
    have hb' := (hspec b hb).2.2
    rcases hcase (by omega) with ⟨c, hc, heq⟩
    exact ⟨a, ha, b, hb, c, hc, heq⟩
  have hcube : ∀ n : ℕ, n ≤ (Set.range greedySidon ∩ Set.Icc 1 n).ncard ^ 3 := fun n ↦ by
    let S : Set ℕ := Set.range greedySidon ∩ Set.Icc 1 n
    have hS_fin : S.Finite := (Set.finite_Icc 1 n).subset Set.inter_subset_right
    let F : Finset ℕ := hS_fin.toFinset
    have hcard : S.ncard = F.card := Set.ncard_eq_toFinset_card S hS_fin
    rw [hcard]
    have hsub : Finset.Icc 1 n ⊆ (F ×ˢ (F ×ˢ F)).image (fun p ↦ p.2.1 + p.2.2 - p.1) := by
      intro m hm
      rw [Finset.mem_Icc] at hm
      by_cases hmF : m ∈ F
      · exact Finset.mem_image.2 ⟨(m, (m, m)), by simp [hmF], by dsimp; omega⟩
      · have hm_not : m ∉ Set.range greedySidon := fun hmr ↦
          hmF (hS_fin.mem_toFinset.2 ⟨hmr, hm⟩)
        have hex : ∃ j, m < greedySidon j :=
          ⟨m + 1, lt_of_le_of_lt (hstrict.id_le m) (hlt_succ m)⟩
        let j := Nat.find hex
        have hj_gt : m < greedySidon j := Nat.find_spec hex
        have hj_ne : j ≠ 0 := by
          intro hj0
          rw [hj0, greedySidon_zero] at hj_gt
          omega
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hj_ne
        have hhi : m < greedySidon (k + 1) := by rwa [hk] at hj_gt
        have hle : greedySidon k ≤ m :=
          not_lt.1 (Nat.find_min hex (show k < j by omega))
        have hlo : greedySidon k < m :=
          lt_of_le_of_ne hle fun heq ↦ hm_not ⟨k, heq⟩
        obtain ⟨a, ha, b, hb, c, hc, heq⟩ := hbetween hlo hhi
        have hmemF : ∀ x ∈ (greedySidon.aux k).1.1, x ∈ F := fun x hx ↦ by
          rcases (haux_spec k).1 x hx with ⟨hxr, hx1, hxle⟩
          exact hS_fin.mem_toFinset.2 ⟨hxr, hx1, by omega⟩
        exact Finset.mem_image.2
          ⟨(a, (b, c)), by simp [hmemF a ha, hmemF b hb, hmemF c hc], by dsimp; omega⟩
    calc n = (Finset.Icc 1 n).card := by simp
      _ ≤ ((F ×ˢ (F ×ˢ F)).image (fun p ↦ p.2.1 + p.2.2 - p.1)).card := Finset.card_le_card hsub
      _ ≤ (F ×ˢ (F ×ˢ F)).card := Finset.card_image_le
      _ = F.card ^ 3 := by simp [Finset.card_product, pow_three]
  refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun n ↦ ?_)
  have h : (n : ℝ) ≤ ((Set.range greedySidon ∩ Set.Icc 1 n).ncard : ℝ) ^ (3 : ℝ) := by
    have hnat : (n : ℝ) ≤ (((Set.range greedySidon ∩ Set.Icc 1 n).ncard ^ 3 : ℕ) : ℝ) :=
      Nat.cast_le.2 (hcube n)
    simpa [Real.rpow_natCast] using hnat
  have hrpow : (n : ℝ) ^ ((1 : ℝ) / 3) ≤ ((Set.range greedySidon ∩ Set.Icc 1 n).ncard : ℝ) := by
    calc (n : ℝ) ^ ((1 : ℝ) / 3)
        ≤ (((Set.range greedySidon ∩ Set.Icc 1 n).ncard : ℝ) ^ (3 : ℝ)) ^ ((1 : ℝ) / 3) :=
          Real.rpow_le_rpow (Nat.cast_nonneg n) h (by positivity)
      _ = ((Set.range greedySidon ∩ Set.Icc 1 n).ncard : ℝ) ^ ((3 : ℝ) * ((1 : ℝ) / 3)) := by
          rw [← Real.rpow_mul (Nat.cast_nonneg _)]
      _ = ((Set.range greedySidon ∩ Set.Icc 1 n).ncard : ℝ) := by norm_num
  rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact hrpow

/--
Erdős and Graham [ErGr80] also asked about the difference set $A - A$ and whether this has
positive density.

[ErGr80] Erdős, P. and Graham, R., Old and new problems and results in combinatorial number
theory. Monographies de L'Enseignement Mathematique (1980).
-/
@[category research open, AMS 5]
theorem erdos_340.variants.sub_hasPosDensity :
    Set.HasPosDensity (Set.range greedySidon - Set.range greedySidon) := by
  sorry

/--
Erdős and Graham [ErGr80] also asked about the difference set $A - A$ and whether this
contains $22$, which it does.

[ErGr80] Erdős, P. and Graham, R., Old and new problems and results in combinatorial number
theory. Monographies de L'Enseignement Mathematique (1980).
-/
@[category research solved, AMS 5]
theorem erdos_340.variants._22_mem_sub :
    22 ∈ Set.range greedySidon - Set.range greedySidon := by
  have h : (22 : ℕ) = greedySidon 14 - greedySidon 13 := by decide +native
  rw [h]
  exact Set.sub_mem_sub (Set.mem_range_self 14) (Set.mem_range_self 13)

/--
The smallest integer which is unknown to be in $A - A$ is $33$.
 -/
@[category research open, question, AMS 5]
theorem erdos_340.variants._33_mem_sub :
    33 ∈ Set.range greedySidon - Set.range greedySidon := by
  sorry

/--
It may be true that all or almost all integers are in $A - A$.
This is the version with all integers.
-/
@[category research open, question, AMS 5]
theorem erdos_340.variants.all_mem_sub :
    ∀ z : ℤ, ∃ i j : ℕ, (greedySidon i : ℤ) - greedySidon j = z := by
  sorry

/-- The integer difference set is symmetric, so it suffices to check natural numbers. -/
@[category test, AMS 5]
theorem all_mem_sub_iff :
    type_of% erdos_340.variants.all_mem_sub ↔
      ∀ n : ℕ, n ∈ Set.range greedySidon - Set.range greedySidon := by
  constructor
  · intro h n
    obtain ⟨i, j, hij⟩ := h n
    exact Set.mem_sub.mpr ⟨_, Set.mem_range_self i, _, Set.mem_range_self j, by omega⟩
  · intro h z
    by_cases hz : z = 0
    · exact ⟨0, 0, by simp [hz]⟩
    obtain ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, hij⟩ := Set.mem_sub.mp (h z.natAbs)
    rcases lt_or_gt_of_ne hz with hneg | hpos
    · exact ⟨j, i, by omega⟩
    · exact ⟨i, j, by omega⟩

-- Formalisation note: there is some slight ambiguity in the meaning of
-- "almost all" so we provide two variants for "all but finitely many"
-- and "outside of a set of density zero"; there may be other reasonable
-- interpretations
/--
It may be true that all or almost all integers are in $A - A$.
-/
@[category research open, question, AMS 5]
theorem erdos_340.variants.cofinite_sub :
    ∀ᶠ n in cofinite, n ∈ Set.range greedySidon - Set.range greedySidon := by
  sorry

/--
It may be true that all or almost all integers are in $A - A$.
-/
@[category research open, question, AMS 5]
theorem erdos_340.variants.co_density_zero_sub :
    ∃ S : Set ℕ, S.HasDensity 0 ∧ ∀ n ∈ Sᶜ, n ∈ Set.range greedySidon - Set.range greedySidon := by
  sorry

end Erdos340
