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

/-!
# Strong Sensitivity Conjecture (`bs(f) ≤ s(f)^2`)

This file formalizes the *strong* sensitivity conjecture, asserting:

For every Boolean function `f : {0,1}^n → {0,1}`,
`bs(f) ≤ s(f)^2`,
where bs(f) denotes block sensitivity and s(f) denotes sensitivity.

Huang's theorem proves a *quartic* upper bound, `bs(f) ≤ s(f)^4`, thereby
resolving the most widely known form of the sensitivity conjecture.

We now ask whether a stronger upper bound holds. Interestingly, the original
paper of Nisan and Szegedy, where the sensitivity conjecture first appeared,
already speculated that a *quadratic* upper bound might be the correct
relation. On the lower bound side, Rubinstein
(https://link.springer.com/article/10.1007/BF01200762) constructed Boolean functions
exhibiting the first quadratic separation. The best gap known before [OAI26],
due to Ambainis and Sun (https://arxiv.org/abs/1108.3494), was
`bs(f) ≥ (2/3)⋅s(f)^2`.

In September 2026 an internal OpenAI model disproved the quadratic bound [OAI26]: it
constructs total Boolean functions with `bs(f) / s(f)^2` arbitrarily large.

*References:*
* [OAI26] [A superquadratic separation between sensitivity and block sensitivity](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/A-superquadratic-separation-between-sensitivity-and-block-sensitivity-September-25-2026/paper.pdf)
  by OpenAI, OpenAI Math Release preprint (2026)
* [Induced Subgraphs of Hypercubes and a Proof of the Sensitivity Conjecture](https://arxiv.org/abs/1907.00847)
  by Hao Huang (see Section 3, Concluding Remarks)
* [Variations on the Sensitivity Conjecture](https://arxiv.org/abs/1011.0354)
  by Pooya Hatami, Raghav Kulkarni, and Denis Pankratov (see Question 3.1)
* [On the Degree of Boolean Functions as Real Polynomials](https://link.springer.com/article/10.1007/BF01263419)
  by Noam Nisan, and Mario Szegedy (see Section 4, Open Problems)
-/

@[expose] public section

namespace StrongSensitivityConjecture

open Finset Function

section Sensitivity

variable {n : ℕ}

/-- Flip operator,
`flip x B` returns input `x` with bits in block `B` inverted. -/
def flip (x : Fin n → Bool) (B : Finset (Fin n)) : Fin n → Bool :=
  fun i => if i ∈ B then !(x i) else x i

/-- Local sensitivity s(f,x),
number of indices where flipping one bit changes the value of `f`. -/
def sensitivityAt (f : (Fin n → Bool) → Bool) (x : Fin n → Bool) : ℕ :=
  #{i | f (flip x {i}) ≠ f x}

/-- Global sensitivity s(f),
maximum sensitivity of `f` over all inputs. -/
def sensitivity (f : (Fin n → Bool) → Bool) : ℕ :=
  univ.sup (sensitivityAt f)

/-- Check validity of block collection (disjoint and sensitive),
A collection of blocks `cB` is valid for `f` at `x` if the blocks are
disjoint and flipping any block changes `f(x)`. -/
def IsValidBlockConfig (f : (Fin n → Bool) → Bool) (x : Fin n → Bool)
    (cB : Finset (Finset (Fin n))) : Prop :=
  (cB : Set (Finset (Fin n))).PairwiseDisjoint id ∧
  ∀ B ∈ cB, f (flip x B) ≠ f x

/-- Local block sensitivity bs(f,x),
maximum size of a collection of sensitive, disjoint blocks for `f` at `x`. -/
noncomputable def blockSensitivityAt (f : (Fin n → Bool) → Bool) (x : Fin n → Bool) : ℕ :=
  open scoped Classical in
  Finset.sup {cB | IsValidBlockConfig f x cB} card

/-- Global block sensitivity of `f`,
maximum block sensitivity of `f` over all inputs. -/
noncomputable def blockSensitivity (f : (Fin n → Bool) → Bool) : ℕ :=
  univ.sup (blockSensitivityAt f)

set_option linter.style.formal_proof_palomar false in
/-- Strong Sensitivity Conjecture,
for every Boolean function `f : {0,1}^n → {0,1}`,
`bs(f) ≤ s(f)^2`.

We call this the *strong* sensitivity conjecture because the original sensitivity
conjecture only asked for a polynomial bound in terms of `s(f)`. Huang's
celebrated result (often called the sensitivity theorem) gives a quartic bound,
`bs(f) ≤ s(f)^4`, thereby settling the original conjecture.

The quadratic bound is false. This was disproved by an internal OpenAI model in September 2026
[OAI26]; see the linked Lean proof. -/
@[category research solved, AMS 68, formal_proof using lean4 at
  "https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Combinatorics/Sensitivity/Separation.lean#L12"]
theorem strong_sensitivity_conjecture :
    ¬ ∀ (n : ℕ) (f : (Fin n → Bool) → Bool), blockSensitivity f ≤ sensitivity f ^ 2 := by
  sorry


/-- Simple test example.
For multiples of four with $n \ge 12$, this Boolean function has block sensitivity
strictly greater than its sensitivity. Source:
[Nisan1989](https://dl.acm.org/doi/10.1145/73007.73038).

`nisanExample(x) = 1` iff the Hamming weight of $x$ is either
$n/2$ or $n/2 + 1$.
The function is symmetric, so its value only depends on the Hamming weight
of the input. -/
@[category test, AMS 68]
def nisanExample (n : ℕ) (x : Fin n → Bool) : Bool :=
  let w := #{i | x i}
  decide ((w : ℚ) ∈ ({(n / 2 : ℚ), (n / 2 : ℚ) + 1} : Finset ℚ))

@[category API, AMS 68]
private lemma nisanExample_eq_true_iff (k : ℕ) (x : Fin (4 * k) → Bool) :
    nisanExample (4 * k) x = true ↔ #{i | x i} = 2 * k ∨ #{i | x i} = 2 * k + 1 := by
  simp only [nisanExample, decide_eq_true_eq, Finset.mem_insert, Finset.mem_singleton]
  have hdiv : ((4 * k : ℕ) : ℚ) / 2 = ((2 * k : ℕ) : ℚ) := by push_cast; ring
  rw [hdiv]
  constructor
  · rintro (h | h)
    · exact Or.inl (by exact_mod_cast h)
    · refine Or.inr ?_
      have h' : (#{i | x i} : ℚ) = ((2 * k + 1 : ℕ) : ℚ) := by
        rw [Nat.cast_add, Nat.cast_one]; exact h
      exact_mod_cast h'
  · rintro (h | h)
    · exact Or.inl (by exact_mod_cast h)
    · exact Or.inr (by rw [h]; push_cast; ring)

@[category API, AMS 68]
private lemma card_filter_false {n : ℕ} (x : Fin n → Bool) :
    #{i | x i} + #{i | x i = false} = n := by
  have hdisj : Disjoint (Finset.univ.filter fun i => x i = true)
      (Finset.univ.filter fun i => x i = false) := by
    rw [Finset.disjoint_filter]; intro i _ h1 h2; rw [h1] at h2; exact Bool.noConfusion h2
  have hunion : (Finset.univ.filter fun i => x i = true) ∪
      (Finset.univ.filter fun i => x i = false) = Finset.univ := by
    ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    cases x i <;> simp
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]

@[category API, AMS 68]
private lemma card_filter_flip {n : ℕ} (x : Fin n → Bool) (B : Finset (Fin n)) :
    #{i | flip x B i} + (B ∩ Finset.univ.filter fun i => x i = true).card =
      #{i | x i} + (B ∩ Finset.univ.filter fun i => x i = false).card := by
  let O := Finset.univ.filter fun i => x i = true
  let Z := Finset.univ.filter fun i => x i = false
  have hO : O = (O \ B) ∪ (B ∩ O) := by
    ext i; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
  have hF : (Finset.univ.filter fun i => flip x B i = true) = (O \ B) ∪ (B ∩ Z) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_sdiff,
      Finset.mem_inter, O, Z, flip]
    by_cases hiB : i ∈ B <;> cases hxi : x i <;> simp [hiB, hxi]
  have hd1 : Disjoint (O \ B) (B ∩ O) := Finset.disjoint_left.mpr fun _ h1 h2 =>
    (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).1
  have hd2 : Disjoint (O \ B) (B ∩ Z) := Finset.disjoint_left.mpr fun _ h1 h2 =>
    (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).1
  have h1 : O.card = (O \ B).card + (B ∩ O).card := by
    rw [← Finset.card_union_of_disjoint hd1, ← hO]
  have h2 : #{i | flip x B i} = (O \ B).card + (B ∩ Z).card := by
    rw [hF, Finset.card_union_of_disjoint hd2]
  change #{i | flip x B i} + (B ∩ O).card = O.card + (B ∩ Z).card
  omega

@[category API, AMS 68]
private lemma card_filter_val_lt {m n : ℕ} (hmn : m ≤ n) :
    #{i : Fin n | decide (i.val < m)} = m := by
  have hbij : #{i : Fin n | decide (i.val < m)} = (Finset.range m).card := by
    refine Finset.card_bij (fun i _ => i.val) ?_ (fun _ _ _ _ h => Fin.ext h) ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hi
      exact Finset.mem_range.mpr hi
    · intro r hr
      have hlt : r < m := Finset.mem_range.mp hr
      exact ⟨⟨r, by omega⟩, by simp [hlt], rfl⟩
  rw [hbij, Finset.card_range]

/-- Assuming `n` is a positive multiple of 4, the sensitivity of `nisanExample`
is $n/2 + 2$. It is achieved by any $x$ with Hamming weight $n/2 + 2$: flipping
any of its $n/2 + 2$ one-bits moves the input into the accepting layer of weight $n/2 + 1$. -/
@[category test, AMS 68]
lemma nisanExample_sensitivity (n : ℕ) (hn : 4 ∣ n) (hn_pos : 0 < n) :
    sensitivity (nisanExample n) = n / 2 + 2 := by
  obtain ⟨k, rfl⟩ := hn
  have hk : 0 < k := by omega
  have hflip_one : ∀ (x : Fin (4 * k) → Bool) (i : Fin (4 * k)),
      x i = true → #{j | flip x {i} j} + 1 = #{j | x j} := by
    intro x i hxi
    have h := card_filter_flip x {i}
    have hO : ({i} ∩ Finset.univ.filter fun j => x j = true).card = 1 := by
      rw [show {i} ∩ (Finset.univ.filter fun j => x j = true) = {i} by
        ext j; simp [hxi]]; simp
    have hZ : ({i} ∩ Finset.univ.filter fun j => x j = false).card = 0 := by
      rw [show {i} ∩ (Finset.univ.filter fun j => x j = false) = ∅ by
        ext j; simp [hxi]]; simp
    omega
  have hflip_zero : ∀ (x : Fin (4 * k) → Bool) (i : Fin (4 * k)),
      x i = false → #{j | flip x {i} j} = #{j | x j} + 1 := by
    intro x i hxi
    have h := card_filter_flip x {i}
    have hO : ({i} ∩ Finset.univ.filter fun j => x j = true).card = 0 := by
      rw [show {i} ∩ (Finset.univ.filter fun j => x j = true) = ∅ by
        ext j; simp [hxi]]; simp
    have hZ : ({i} ∩ Finset.univ.filter fun j => x j = false).card = 1 := by
      rw [show {i} ∩ (Finset.univ.filter fun j => x j = false) = {i} by
        ext j; simp [hxi]]; simp
    omega
  -- Upper bound: `sensitivity (nisanExample (4 * k)) ≤ 2 * k + 2`.
  have hle : sensitivity (nisanExample (4 * k)) ≤ 2 * k + 2 := by
    rw [sensitivity]
    refine Finset.sup_le fun x _ => ?_
    set w := #{j | x j}
    have hcomp := card_filter_false x
    rw [sensitivityAt]
    by_cases hA : w = 2 * k ∨ w = 2 * k + 2
    · have hsub : (Finset.univ.filter fun i =>
          nisanExample (4 * k) (flip x {i}) ≠ nisanExample (4 * k) x) ⊆
          (Finset.univ.filter fun i => x i = true) := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        by_contra hxi
        have h0 := hflip_zero x i (Bool.eq_false_iff.mpr hxi)
        apply hi
        rcases hA with hw | hw
        · rw [(nisanExample_eq_true_iff k x).mpr (Or.inl hw),
            (nisanExample_eq_true_iff k _).mpr (Or.inr (by omega))]
        · have hfx : nisanExample (4 * k) x = false := Bool.eq_false_iff.mpr fun h => by
            rcases (nisanExample_eq_true_iff k x).mp h with h' | h' <;> omega
          have hff : nisanExample (4 * k) (flip x {i}) = false := Bool.eq_false_iff.mpr fun h => by
            rcases (nisanExample_eq_true_iff k _).mp h with h' | h' <;> omega
          rw [hfx, hff]
      exact (Finset.card_le_card hsub).trans (by omega)
    · by_cases hB : w = 2 * k + 1 ∨ w + 1 = 2 * k
      · have hsub : (Finset.univ.filter fun i =>
            nisanExample (4 * k) (flip x {i}) ≠ nisanExample (4 * k) x) ⊆
            (Finset.univ.filter fun i => x i = false) := by
          intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          by_contra hxi
          have h1 := hflip_one x i (Bool.eq_true_of_not_eq_false hxi)
          apply hi
          rcases hB with hw | hw
          · rw [(nisanExample_eq_true_iff k x).mpr (Or.inr hw),
              (nisanExample_eq_true_iff k _).mpr (Or.inl (by omega))]
          · have hfx : nisanExample (4 * k) x = false := Bool.eq_false_iff.mpr fun h => by
              rcases (nisanExample_eq_true_iff k x).mp h with h' | h' <;> omega
            have hff : nisanExample (4 * k) (flip x {i}) = false :=
              Bool.eq_false_iff.mpr fun h => by
                rcases (nisanExample_eq_true_iff k _).mp h with h' | h' <;> omega
            rw [hfx, hff]
        exact (Finset.card_le_card hsub).trans (by omega)
      · have hempty : (Finset.univ.filter fun i =>
            nisanExample (4 * k) (flip x {i}) ≠ nisanExample (4 * k) x) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro i _
          push Not
          have hfx : nisanExample (4 * k) x = false := Bool.eq_false_iff.mpr fun h => by
            rcases (nisanExample_eq_true_iff k x).mp h with h' | h' <;> omega
          have hff : nisanExample (4 * k) (flip x {i}) = false := by
            refine Bool.eq_false_iff.mpr fun h => ?_
            cases hxi : x i
            · have := hflip_zero x i hxi
              rcases (nisanExample_eq_true_iff k _).mp h with h' | h' <;> omega
            · have := hflip_one x i hxi
              rcases (nisanExample_eq_true_iff k _).mp h with h' | h' <;> omega
          rw [hfx, hff]
        rw [hempty, Finset.card_empty]
        omega
  -- Lower bound: witnessed by `x` with weight `2 * k + 2`.
  have hge : 2 * k + 2 ≤ sensitivity (nisanExample (4 * k)) := by
    let x : Fin (4 * k) → Bool := fun i => decide (i.val < 2 * k + 2)
    have hwx : #{i | x i} = 2 * k + 2 := card_filter_val_lt (by omega)
    have hsens : sensitivityAt (nisanExample (4 * k)) x = 2 * k + 2 := by
      rw [sensitivityAt]
      have heq : (Finset.univ.filter fun i =>
          nisanExample (4 * k) (flip x {i}) ≠ nisanExample (4 * k) x) =
          (Finset.univ.filter fun i => x i = true) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hfx : nisanExample (4 * k) x = false := Bool.eq_false_iff.mpr fun h => by
          rcases (nisanExample_eq_true_iff k x).mp h with h' | h' <;> omega
        constructor
        · intro hne
          by_contra hxi
          have := hflip_zero x i (Bool.eq_false_iff.mpr hxi)
          have hff : nisanExample (4 * k) (flip x {i}) = false := Bool.eq_false_iff.mpr fun h => by
            rcases (nisanExample_eq_true_iff k _).mp h with h' | h' <;> omega
          exact hne (by rw [hfx, hff])
        · intro hxt
          have := hflip_one x i hxt
          rw [hfx, (nisanExample_eq_true_iff k _).mpr (Or.inr (by omega))]
          decide
      rw [heq, hwx]
    have hsup : sensitivityAt (nisanExample (4 * k)) x ≤ sensitivity (nisanExample (4 * k)) :=
      Finset.le_sup (f := sensitivityAt (nisanExample (4 * k))) (Finset.mem_univ x)
    omega
  omega

/-- Assuming `n` is a multiple of 4 and $n \ge 8$, the block sensitivity of
`nisanExample` is $3n/4$, achieved by any $x$ with Hamming weight $n/2$.
An optimal block configuration uses all $n/2$ one-bits as singleton blocks
and forms $n/4$ disjoint size-2 blocks from the zero-bits. -/
@[category test, AMS 68]
lemma nisanExample_blockSensitivity (n : ℕ) (hn : 4 ∣ n) (hn_large : 8 ≤ n) :
    blockSensitivity (nisanExample n) = 3 * n / 4 := by
  obtain ⟨k, rfl⟩ := hn
  have hk : 2 ≤ k := by omega
  have hsum_inter_le : ∀ (cB : Finset (Finset (Fin (4 * k)))) (S : Finset (Fin (4 * k))),
      (cB : Set (Finset (Fin (4 * k)))).PairwiseDisjoint id →
      ∑ B ∈ cB, (B ∩ S).card ≤ S.card := by
    intro cB S hpd
    have hpd' : (cB : Set (Finset (Fin (4 * k)))).PairwiseDisjoint (fun B => B ∩ S) :=
      fun _ h1 _ h2 hne => (hpd h1 h2 hne).mono Finset.inter_subset_left Finset.inter_subset_left
    rw [← Finset.card_biUnion hpd']
    exact Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ => Finset.inter_subset_right)
  -- Upper bound: `blockSensitivity (nisanExample (4 * k)) ≤ 3 * k`.
  have hle : blockSensitivity (nisanExample (4 * k)) ≤ 3 * k := by
    rw [blockSensitivity]
    refine Finset.sup_le fun x _ => ?_
    rw [blockSensitivityAt]
    refine Finset.sup_le fun cB hcB => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hcB
    obtain ⟨hpd, hsens⟩ := hcB
    let O := Finset.univ.filter fun i => x i = true
    let Z := Finset.univ.filter fun i => x i = false
    have hOZ : O.card + Z.card = 4 * k := card_filter_false x
    have hsumO : ∑ B ∈ cB, (B ∩ O).card ≤ O.card := hsum_inter_le cB O hpd
    have hsumZ : ∑ B ∈ cB, (B ∩ Z).card ≤ Z.card := hsum_inter_le cB Z hpd
    have hfw_of : ∀ B, #{i | flip x B i} + (B ∩ O).card = O.card + (B ∩ Z).card :=
      fun B => card_filter_flip x B
    have hbound_d : ∀ (d : ℕ) (S : Finset (Fin (4 * k))), 1 ≤ d →
        (∀ B ∈ cB, d ≤ (B ∩ S).card) → ∑ B ∈ cB, (B ∩ S).card ≤ S.card →
        (d = 1 → S.card ≤ 3 * k) → S.card ≤ 4 * k → cB.card ≤ 3 * k := by
      intro d S hd hge hsum hd1 hS
      have hmul : d * cB.card ≤ S.card := by
        calc d * cB.card = ∑ _ ∈ cB, d := by simp [mul_comm]
          _ ≤ ∑ B ∈ cB, (B ∩ S).card := Finset.sum_le_sum hge
          _ ≤ S.card := hsum
      by_cases h1 : d = 1
      · rw [h1, one_mul] at hmul; exact hmul.trans (hd1 h1)
      · have h2 : 2 * cB.card ≤ d * cB.card := Nat.mul_le_mul_right _ (by omega)
        omega
    by_cases hw0 : O.card = 2 * k
    · have h2 : ∀ B ∈ cB, 2 ≤ 2 * (B ∩ O).card + (B ∩ Z).card := by
        intro B hB
        have hfx := (nisanExample_eq_true_iff k x).mpr (Or.inl hw0)
        have hff : nisanExample (4 * k) (flip x B) = false :=
          Bool.eq_false_iff.mpr fun h => hsens B hB (by rw [h, hfx])
        have hfw := hfw_of B
        have hnot : ¬ (#{i | flip x B i} = 2 * k ∨ #{i | flip x B i} = 2 * k + 1) :=
          fun h => Bool.noConfusion (hff.symm.trans ((nisanExample_eq_true_iff k _).mpr h))
        omega
      have htot : 2 * cB.card ≤ 2 * O.card + Z.card := by
        calc 2 * cB.card = ∑ _ ∈ cB, 2 := by simp [mul_comm]
          _ ≤ ∑ B ∈ cB, (2 * (B ∩ O).card + (B ∩ Z).card) := Finset.sum_le_sum h2
          _ = 2 * (∑ B ∈ cB, (B ∩ O).card) + ∑ B ∈ cB, (B ∩ Z).card := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          _ ≤ 2 * O.card + Z.card := by omega
      omega
    · by_cases hw1 : O.card = 2 * k + 1
      · have h2 : ∀ B ∈ cB, 2 ≤ (B ∩ O).card + 2 * (B ∩ Z).card := by
          intro B hB
          have hfx := (nisanExample_eq_true_iff k x).mpr (Or.inr hw1)
          have hff : nisanExample (4 * k) (flip x B) = false :=
            Bool.eq_false_iff.mpr fun h => hsens B hB (by rw [h, hfx])
          have hfw := hfw_of B
          have hnot : ¬ (#{i | flip x B i} = 2 * k ∨ #{i | flip x B i} = 2 * k + 1) :=
            fun h => Bool.noConfusion (hff.symm.trans ((nisanExample_eq_true_iff k _).mpr h))
          omega
        have htot : 2 * cB.card ≤ O.card + 2 * Z.card := by
          calc 2 * cB.card = ∑ _ ∈ cB, 2 := by simp [mul_comm]
            _ ≤ ∑ B ∈ cB, ((B ∩ O).card + 2 * (B ∩ Z).card) := Finset.sum_le_sum h2
            _ = (∑ B ∈ cB, (B ∩ O).card) + 2 * ∑ B ∈ cB, (B ∩ Z).card := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum]
            _ ≤ O.card + 2 * Z.card := by omega
        omega
      · have hfx : nisanExample (4 * k) x = false := Bool.eq_false_iff.mpr fun h => by
          have h' : O.card = 2 * k ∨ O.card = 2 * k + 1 := (nisanExample_eq_true_iff k x).mp h
          rcases h' with h' | h' <;> omega
        by_cases hw_lo : O.card < 2 * k
        · refine hbound_d (2 * k - O.card) Z (by omega) (fun B hB => ?_) hsumZ (by omega)
            (by omega)
          have hff : nisanExample (4 * k) (flip x B) = true :=
            Bool.eq_true_of_not_eq_false (by rw [← hfx]; exact hsens B hB)
          have hfw := hfw_of B
          rcases (nisanExample_eq_true_iff k _).mp hff with h' | h' <;> omega
        · refine hbound_d (O.card - (2 * k + 1)) O (by omega) (fun B hB => ?_) hsumO (by omega)
            (by omega)
          have hff : nisanExample (4 * k) (flip x B) = true :=
            Bool.eq_true_of_not_eq_false (by rw [← hfx]; exact hsens B hB)
          have hfw := hfw_of B
          rcases (nisanExample_eq_true_iff k _).mp hff with h' | h' <;> omega
  -- Lower bound: `3 * k ≤ blockSensitivity (nisanExample (4 * k))`.
  have hge : 3 * k ≤ blockSensitivity (nisanExample (4 * k)) := by
    let x : Fin (4 * k) → Bool := fun i => decide (i.val < 2 * k)
    have hwx : #{i | x i} = 2 * k := card_filter_val_lt (by omega)
    let B : Fin (2 * k) ⊕ Fin k → Finset (Fin (4 * k))
      | Sum.inl i => {⟨i.val, by omega⟩}
      | Sum.inr j => {⟨2 * k + 2 * j.val, by omega⟩, ⟨2 * k + 2 * j.val + 1, by omega⟩}
    have hB_disj : ∀ a b, a ≠ b → Disjoint (B a) (B b) := by
      have hlr : ∀ (i : Fin (2 * k)) (j : Fin k), Disjoint (B (Sum.inl i)) (B (Sum.inr j)) := by
        intro i j
        rw [Finset.disjoint_left]
        intro u hu1 hu2
        simp only [B, Finset.mem_singleton] at hu1
        simp only [B, Finset.mem_insert, Finset.mem_singleton] at hu2
        subst hu1; rcases hu2 with h | h <;> (have := Fin.mk.inj h; omega)
      intro a b hab
      cases a with
      | inl i₁ =>
        cases b with
        | inl i₂ =>
          rw [Finset.disjoint_singleton]
          intro h; exact hab (congrArg Sum.inl (Fin.ext (Fin.mk.inj h)))
        | inr j => exact hlr i₁ j
      | inr j₁ =>
        cases b with
        | inl i => exact (hlr i j₁).symm
        | inr j₂ =>
          rw [Finset.disjoint_left]
          intro u hu1 hu2
          simp only [B, Finset.mem_insert, Finset.mem_singleton] at hu1 hu2
          rcases hu1 with rfl | rfl <;> rcases hu2 with h | h <;>
            (have := Fin.mk.inj h; exact hab (congrArg Sum.inr (Fin.ext (by omega))))
    have hB_inj : Function.Injective B := by
      intro a b h
      by_contra hne
      have hd := hB_disj a b hne
      rw [h, disjoint_self] at hd
      cases b <;> simp [B] at hd
    let cB := Finset.univ.image B
    have hcB_card : cB.card = 3 * k := by
      rw [Finset.card_image_of_injective _ hB_inj, Finset.card_univ, Fintype.card_sum,
        Fintype.card_fin, Fintype.card_fin]
      omega
    have hvalid : IsValidBlockConfig (nisanExample (4 * k)) x cB := by
      refine ⟨?_, ?_⟩
      · intro A hA C hC hne
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hA)
        obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hC)
        exact hB_disj a b fun h => hne (congrArg B h)
      · intro S hS
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hS
        have hfx := (nisanExample_eq_true_iff k x).mpr (Or.inl hwx)
        have hfw := card_filter_flip x (B a)
        cases a with
        | inl i =>
          have hO : (B (Sum.inl i) ∩ Finset.univ.filter fun u => x u = true).card = 1 := by
            rw [show B (Sum.inl i) ∩ (Finset.univ.filter fun u => x u = true) = B (Sum.inl i) by
              ext u; simp [B, x, i.isLt]]; simp [B]
          have hZ : (B (Sum.inl i) ∩ Finset.univ.filter fun u => x u = false).card = 0 := by
            rw [show B (Sum.inl i) ∩ (Finset.univ.filter fun u => x u = false) = ∅ by
              ext u; simp [B, x, i.isLt]]; simp
          have hff : nisanExample (4 * k) (flip x (B (Sum.inl i))) = false :=
            Bool.eq_false_iff.mpr fun h => by
              rcases (nisanExample_eq_true_iff k _).mp h with h' | h' <;> omega
          rw [hfx, hff]; decide
        | inr j =>
          have hO : (B (Sum.inr j) ∩ Finset.univ.filter fun u => x u = true).card = 0 := by
            rw [show B (Sum.inr j) ∩ (Finset.univ.filter fun u => x u = true) = ∅ by
              ext u; simp only [B, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
                Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
                not_and]
              rintro (rfl | rfl) <;> (simp [x]; try omega)]; simp
          have hZ : (B (Sum.inr j) ∩ Finset.univ.filter fun u => x u = false).card = 2 := by
            rw [show B (Sum.inr j) ∩ (Finset.univ.filter fun u => x u = false) = B (Sum.inr j) by
              ext u; simp only [B, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
                Finset.mem_filter, Finset.mem_univ, true_and, and_iff_left_iff_imp]
              rintro (rfl | rfl) <;> (simp [x]; try omega)]
            rw [Finset.card_pair]
            intro h; have := Fin.mk.inj h; omega
          have hff : nisanExample (4 * k) (flip x (B (Sum.inr j))) = false :=
            Bool.eq_false_iff.mpr fun h => by
              rcases (nisanExample_eq_true_iff k _).mp h with h' | h' <;> omega
          rw [hfx, hff]; decide
    have hle_at : cB.card ≤ blockSensitivityAt (nisanExample (4 * k)) x := by
      rw [blockSensitivityAt]; exact Finset.le_sup (f := Finset.card) (by simp [hvalid])
    have hle_bs : blockSensitivityAt (nisanExample (4 * k)) x ≤
        blockSensitivity (nisanExample (4 * k)) :=
      Finset.le_sup (f := blockSensitivityAt (nisanExample (4 * k))) (Finset.mem_univ x)
    omega
  omega

end Sensitivity
end StrongSensitivityConjecture
