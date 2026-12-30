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
/-
Copyright 2026 Chris Wiseman.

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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Tactic
public import FormalConjecturesForMathlib.Combinatorics.BalisterGyoriSchelp.EvenFlag
public import FormalConjecturesForMathlib.Combinatorics.BalisterGyoriSchelp.Pauli

@[expose] public section

namespace BGS

/-- 2-adic valuation of `n!`, defined directly via Legendre's recursion `⌊n/2⌋ + v2Fact ⌊n/2⌋`. -/
def v2Fact : ℕ → ℕ
  | 0 => 0
  | n + 1 => (n + 1) / 2 + v2Fact ((n + 1) / 2)
termination_by n => n

/-- 2-adic valuation of a positive natural number `n` (`0` for `n = 0`). -/
def v2Nat : ℕ → ℕ
  | 0 => 0
  | n + 1 => if (n + 1) % 2 = 0 then 1 + v2Nat ((n + 1) / 2) else 0
termination_by n => n

lemma v2Fact_even (m : ℕ) : v2Fact (2 * m) = m + v2Fact m := by
  cases m with
  | zero => simp [v2Fact]
  | succ m =>
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, v2Fact]
      have h : (2 * m + 1 + 1) / 2 = m + 1 := by omega
      rw [h]

lemma v2Fact_odd (m : ℕ) : v2Fact (2 * m + 1) = m + v2Fact m := by
  rw [v2Fact]
  have h : (2 * m + 1) / 2 = m := by omega
  rw [h]

lemma v2Fact_pow_two (h : ℕ) : v2Fact (2 ^ h) = 2 ^ h - 1 := by
  induction h with
  | zero => rw [pow_zero, v2Fact.eq_def]; simp [v2Fact]
  | succ h ih =>
      rw [pow_succ', v2Fact_even, ih]
      have hpos : 1 ≤ 2 ^ h := Nat.one_le_pow h 2 (by norm_num)
      omega

lemma v2Nat_even {m : ℕ} (hm : 0 < m) : v2Nat (2 * m) = 1 + v2Nat m := by
  cases m with
  | zero => omega
  | succ m =>
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, v2Nat]
      have hmod : (2 * m + 1 + 1) % 2 = 0 := by omega
      have hdiv : (2 * m + 1 + 1) / 2 = m + 1 := by omega
      rw [if_pos hmod, hdiv]

lemma v2Nat_odd (m : ℕ) : v2Nat (2 * m + 1) = 0 := by
  rw [v2Nat]
  have hmod : (2 * m + 1) % 2 ≠ 0 := by omega
  rw [if_neg hmod]

/-- Every positive `k` factors as `2^(v2Nat k) * oddPart` with `oddPart` odd. -/
lemma exists_odd_factor : ∀ (k : ℕ), 0 < k → ∃ q : ℕ, k = 2 ^ v2Nat k * q ∧ q % 2 = 1 := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
      intro hk
      by_cases hmod : k % 2 = 0
      · have hm : 0 < k / 2 := by omega
        have hkeq : k = 2 * (k / 2) := by omega
        rcases ih (k / 2) (by omega) hm with ⟨q, hq, hodd⟩
        refine ⟨q, ?_, hodd⟩
        rw [hkeq, v2Nat_even hm, add_comm, pow_succ', mul_assoc, ← hq]
      · have hkeq : k = 2 * (k / 2) + 1 := by omega
        refine ⟨k, ?_, by omega⟩
        rw [hkeq, v2Nat_odd, pow_zero, one_mul]

/-- Key Legendre-free inequality for proper subsets: for `1 ≤ k < 2 ^ t`,
`k + v2Nat k ≤ t + v2Fact k`. -/
lemma proper_subset_v2_ineq : ∀ (t k : ℕ), 1 ≤ k → k < 2 ^ t → k + v2Nat k ≤ t + v2Fact k
  | 0, k, hk1, hkt => by simp at hkt; omega
  | t + 1, k, hk1, hkt => by
      by_cases hmod : k % 2 = 0
      · let m := k / 2
        have hm1 : 1 ≤ m := by omega
        have hmt : m < 2 ^ t := by rw [pow_succ'] at hkt; omega
        have hkeq : k = 2 * m := by omega
        have ih := proper_subset_v2_ineq t m hm1 hmt
        rw [hkeq, v2Nat_even (by omega), v2Fact_even]
        omega
      · let m := k / 2
        have hkeq : k = 2 * m + 1 := by omega
        rw [hkeq, v2Nat_odd, v2Fact_odd]
        by_cases hm0 : m = 0
        · rw [hm0]; simp [v2Fact]
        · have hm1 : 1 ≤ m := by omega
          have hmt : m < 2 ^ t := by rw [pow_succ'] at hkt; omega
          have ih := proper_subset_v2_ineq t m hm1 hmt
          omega

/-- Sum of `wordSign` over all permutations of `Fin k`. -/
def permWordSum {s k : ℕ} (f : Fin k → Symp s) : ℤ :=
  ∑ σ : Equiv.Perm (Fin k), wordSign ((List.finRange k).map (f ∘ σ))

lemma permWordSum_comp_equiv {s k : ℕ} (f : Fin k → Symp s) (τ : Equiv.Perm (Fin k)) :
    permWordSum (f ∘ τ) = permWordSum f := by
  unfold permWordSum
  refine Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ => ?_
  rfl

/-- Perfect matching of `Fin n` represented as a `Finset` of disjoint 2-element `Finset`s. -/
def IsMatching {n : ℕ} (P : Finset (Finset (Fin n))) : Prop :=
  (∀ e ∈ P, e.card = 2) ∧
  (∀ e₁ ∈ P, ∀ e₂ ∈ P, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
  P.biUnion id = Finset.univ

instance {n : ℕ} (P : Finset (Finset (Fin n))) : Decidable (IsMatching P) := by
  unfold IsMatching; infer_instance

lemma card_of_isMatching {m : ℕ} {P : Finset (Finset (Fin (2 * m)))} (hP : IsMatching P) :
    P.card = m := by
  have h1 : (P.biUnion id).card = ∑ e ∈ P, e.card :=
    Finset.card_biUnion fun e₁ h₁ e₂ h₂ hne => hP.2.1 e₁ h₁ e₂ h₂ hne
  rw [hP.2.2, Finset.card_univ, Fintype.card_fin] at h1
  have h2 : ∑ e ∈ P, e.card = P.card * 2 := by
    rw [Finset.sum_congr rfl fun e he => hP.1 e he, Finset.sum_const, smul_eq_mul]
  omega

/-- Combined symplectic vector of a pair `e : Finset (Fin n)`. -/
def pairVec {s n : ℕ} (f : Fin n → Symp s) (e : Finset (Fin n)) : Symp s :=
  ∑ x ∈ e, f x

/-- Commutativity condition on a pair `e`: all pairs in `e` have `omega = 0`. -/
def pairComm {s n : ℕ} (f : Fin n → Symp s) (e : Finset (Fin n)) : Prop :=
  ∀ x ∈ e, ∀ y ∈ e, omega (f x) (f y) = 0

instance {s n : ℕ} (f : Fin n → Symp s) (e : Finset (Fin n)) : Decidable (pairComm f e) := by
  unfold pairComm; infer_instance

/-- Canonical sign `wordSign [f (min e), f (max e)]` of a 2-element set `e`. -/
def pairSign {s n : ℕ} (f : Fin n → Symp s) (e : Finset (Fin n)) : ℤ :=
  if h : e.Nonempty then wordSign [f (e.min' h), f (e.max' h)] else 1

lemma pairSign_abs_one {s n : ℕ} (f : Fin n → Symp s) (e : Finset (Fin n)) :
    pairSign f e = 1 ∨ pairSign f e = -1 := by
  unfold pairSign
  split_ifs
  · exact wordSign_abs_one _
  · left; rfl

lemma card_two_eq_pair_min_max {n : ℕ} {e : Finset (Fin n)} (he : e.card = 2) :
    ∃ hne : e.Nonempty, e.min' hne < e.max' hne ∧ e = {e.min' hne, e.max' hne} := by
  have hne : e.Nonempty := Finset.card_pos.mp (by omega)
  refine ⟨hne, ?_, ?_⟩
  · have hle : e.min' hne ≤ e.max' hne := Finset.min'_le _ _ (Finset.max'_mem e hne)
    refine lt_of_le_of_ne hle fun heq => ?_
    have hsub : e ⊆ {e.min' hne} := fun x hx => by
      have h1 : e.min' hne ≤ x := Finset.min'_le _ _ hx
      have h2 : x ≤ e.max' hne := Finset.le_max' _ _ hx
      rw [← heq] at h2
      exact Finset.mem_singleton.mpr (le_antisymm h2 h1)
    have hcard := Finset.card_le_card hsub
    simp at hcard
    omega
  · have hsub : {e.min' hne, e.max' hne} ⊆ e := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.min'_mem e hne
      · exact Finset.max'_mem e hne
    have hlt : e.min' hne ≠ e.max' hne := by
      intro heq
      have hsub1 : e ⊆ {e.min' hne} := fun x hx => by
        have h1 : e.min' hne ≤ x := Finset.min'_le _ _ hx
        have h2 : x ≤ e.max' hne := Finset.le_max' _ _ hx
        rw [← heq] at h2
        exact Finset.mem_singleton.mpr (le_antisymm h2 h1)
      have hcard := Finset.card_le_card hsub1
      simp at hcard
      omega
    have hcard : ({e.min' hne, e.max' hne} : Finset (Fin n)).card = 2 := Finset.card_pair hlt
    exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm

/-- Good perfect matchings of `Fin (2 * m)` for `f`: every matched pair commutes (`omega = 0`). -/
def GoodMatchings {s m : ℕ} (f : Fin (2 * m) → Symp s) :
    Finset (Finset (Finset (Fin (2 * m)))) :=
  Finset.univ.filter fun P => IsMatching P ∧ ∀ e ∈ P, pairComm f e

/-- Canonical indexing `Fin m ≃ {e // e ∈ P}` for any matching `P` of `Fin (2 * m)`. -/
noncomputable def matchingEquiv {m : ℕ} {P : Finset (Finset (Fin (2 * m)))} (hP : IsMatching P) :
    Fin m ≃ {e // e ∈ P} :=
  (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, card_of_isMatching hP])).symm

/-- Block-concatenation formula for `wordSign` of `m` pairs. -/
lemma wordSign_flatten_pairs {s : ℕ} :
    ∀ (m : ℕ) (a b : Fin m → Symp s),
      wordSign ((List.finRange (2 * m)).map fun i =>
        if i.1 % 2 = 0 then a ⟨i.1 / 2, by omega⟩ else b ⟨i.1 / 2, by omega⟩) =
      wordSign ((List.finRange m).map fun r => a r + b r) *
        ∏ r : Fin m, wordSign [a r, b r]
  | 0, _, _ => by simp [wordSign]
  | m + 1, a, b => by
      -- Split off the first pair `(a 0, b 0)` from the list of length `2*(m+1)`:
      have hlist :
          ((List.finRange (2 * (m + 1))).map fun i =>
            if i.1 % 2 = 0 then a ⟨i.1 / 2, by omega⟩ else b ⟨i.1 / 2, by omega⟩) =
          [a 0, b 0] ++
          ((List.finRange (2 * m)).map fun i =>
            if i.1 % 2 = 0 then a ⟨i.1 / 2 + 1, by omega⟩ else b ⟨i.1 / 2 + 1, by omega⟩) := by
        apply List.ext_getElem
        · simp; omega
        · intro i h1 h2
          rcases i with _ | _ | i
          · simp
          · have h1m : 1 % (2 * (m + 1)) = 1 := Nat.mod_eq_of_lt (by omega)
            simp [h1m]
          · simp only [List.getElem_map, List.getElem_finRange, List.cons_append,
              List.getElem_cons_succ, List.nil_append]
            have hmod : (i + 2) % 2 = i % 2 := by omega
            have hdiv : (i + 2) / 2 = i / 2 + 1 := by omega
            simp [hmod, hdiv]
      rw [hlist, wordSign_append]
      have ih := wordSign_flatten_pairs m (fun r => a r.succ) (fun r => b r.succ)
      have htail_eq :
          ((List.finRange (2 * m)).map fun i =>
            if i.1 % 2 = 0 then a ⟨i.1 / 2 + 1, by omega⟩ else b ⟨i.1 / 2 + 1, by omega⟩) =
          ((List.finRange (2 * m)).map fun i =>
            if i.1 % 2 = 0 then (fun r : Fin m => a r.succ) ⟨i.1 / 2, by omega⟩
            else (fun r : Fin m => b r.succ) ⟨i.1 / 2, by omega⟩) := by
        rfl
      rw [htail_eq, ih]
      -- Compute sum of first coordinates of the tail list:
      have hsum_fst : ∀ (k : ℕ) (a' b' : Fin k → Symp s),
          (((List.finRange (2 * k)).map fun i =>
            if i.1 % 2 = 0 then a' ⟨i.1 / 2, by omega⟩ else b' ⟨i.1 / 2, by omega⟩).map Prod.fst).sum =
          (((List.finRange k).map fun r => a' r + b' r).map Prod.fst).sum := by
        intro k
        induction k with
        | zero => intro _ _; simp
        | succ k ihk =>
            intro a' b'
            have hl :
                ((List.finRange (2 * (k + 1))).map fun i =>
                  if i.1 % 2 = 0 then a' ⟨i.1 / 2, by omega⟩ else b' ⟨i.1 / 2, by omega⟩) =
                [a' 0, b' 0] ++
                ((List.finRange (2 * k)).map fun i =>
                  if i.1 % 2 = 0 then (fun r : Fin k => a' r.succ) ⟨i.1 / 2, by omega⟩
                  else (fun r : Fin k => b' r.succ) ⟨i.1 / 2, by omega⟩) := by
              apply List.ext_getElem
              · simp; omega
              · intro i h1 h2
                rcases i with _ | _ | i
                · simp
                · have h1k : 1 % (2 * (k + 1)) = 1 := Nat.mod_eq_of_lt (by omega)
                  simp [h1k]
                · simp only [List.getElem_map, List.getElem_finRange, List.cons_append,
                    List.getElem_cons_succ, List.nil_append, Fin.succ]
                  have hmod : (i + 2) % 2 = i % 2 := by omega
                  have hdiv : (i + 2) / 2 = i / 2 + 1 := by omega
                  simp [hmod, hdiv]
            rw [hl, List.map_append, List.sum_append,
              ihk (fun r => a' r.succ) (fun r => b' r.succ), List.finRange_succ, List.map_cons,
              List.map_cons, List.sum_cons, List.map_map, List.map_map]
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
              Prod.fst_add, Function.comp_def, add_assoc]
            rw [List.map_map]
            rfl
      rw [hsum_fst m (fun r => a r.succ) (fun r => b r.succ)]
      rw [List.finRange_succ, List.map_cons, List.map_map, wordSign, Fin.prod_univ_succ]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        Function.comp_def, wordSign, dot2_zero_left, signInt_zero, mul_one, List.map_map,
        Prod.snd_add]
      ring

lemma wordSign_pair_add_swap {s : ℕ} (u w : Symp s) :
    wordSign [u, w] + wordSign [w, u] =
      if omega u w = 0 then 2 * wordSign [u, w] else 0 := by
  simp only [wordSign_pair, omega]
  rcases zmod2_eq_zero_or_one (dot2 w.1 u.2) with h1 | h1 <;>
    rcases zmod2_eq_zero_or_one (dot2 u.1 w.2) with h2 | h2 <;>
    simp [h1, h2, signInt, zmod2_add_self]

private noncomputable def mkMatchPerm {m : ℕ}
    (P : Finset (Finset (Fin (2 * m)))) (hP : IsMatching P)
    (ord : Equiv.Perm (Fin m)) (flip : Fin m → Bool) :
    Equiv.Perm (Fin (2 * m)) := by
  let eP := matchingEquiv hP
  let toF : Fin (2 * m) → Fin (2 * m) := fun i =>
    let e := (eP (ord ⟨i.1 / 2, by omega⟩)).1
    have he : e.card = 2 := hP.1 e (eP _).2
    have hne : e.Nonempty := Finset.card_pos.mp (by omega)
    if (i.1 % 2 = 0) != flip ⟨i.1 / 2, by omega⟩ then e.min' hne else e.max' hne
  have hinj : Function.Injective toF := by
    intro i₁ i₂ heq
    let r₁ : Fin m := ⟨i₁.1 / 2, by omega⟩
    let r₂ : Fin m := ⟨i₂.1 / 2, by omega⟩
    let e₁ := (eP (ord r₁)).1
    let e₂ := (eP (ord r₂)).1
    have h1mem : toF i₁ ∈ e₁ := by
      dsimp only [toF, e₁, r₁]
      split_ifs
      · exact Finset.min'_mem _ _
      · exact Finset.max'_mem _ _
    have h2mem : toF i₂ ∈ e₂ := by
      dsimp only [toF, e₂, r₂]
      split_ifs
      · exact Finset.min'_mem _ _
      · exact Finset.max'_mem _ _
    have he12 : e₁ = e₂ := by
      by_contra hne
      have hdisj := hP.2.1 e₁ (eP _).2 e₂ (eP _).2 hne
      exact Finset.disjoint_left.mp hdisj h1mem (heq ▸ h2mem)
    have hr : r₁ = r₂ := ord.injective (eP.injective (Subtype.ext he12))
    have hdiv : i₁.1 / 2 = i₂.1 / 2 := congr_arg Fin.val hr
    have hne_mm : ∀ (hne : e₂.Nonempty), e₂.min' hne ≠ e₂.max' hne := fun hne => by
      rcases card_two_eq_pair_min_max (hP.1 e₂ (eP _).2) with ⟨hne', hlt, _⟩
      exact ne_of_lt hlt
    have hmod : i₁.1 % 2 = i₂.1 % 2 := by
      by_contra hne_m
      dsimp only [toF] at heq
      have hr' : (⟨i₁.1 / 2, by omega⟩ : Fin m) = ⟨i₂.1 / 2, by omega⟩ := hr
      simp only [hr'] at heq
      by_cases hb1 : i₁.1 % 2 = 0 <;>
        by_cases hb2 : i₂.1 % 2 = 0 <;>
        cases hf : flip ⟨i₂.1 / 2, by omega⟩
      all_goals
        try omega
        try (simp only [hb1, hb2, hf, decide_true, decide_false, bne_self_eq_false, Bool.true_bne,
          Bool.false_bne, Bool.false_eq_true, ↓reduceIte] at heq; exact hne_mm _ heq)
        try (simp only [hb1, hb2, hf, decide_true, decide_false, bne_self_eq_false, Bool.true_bne,
          Bool.false_bne, Bool.false_eq_true, ↓reduceIte] at heq; exact hne_mm _ heq.symm)
    ext; omega
  exact Equiv.ofBijective toF ((Fintype.bijective_iff_injective_and_card toF).mpr ⟨hinj, rfl⟩)

private lemma mkMatchPerm_apply {m : ℕ}
    (P : Finset (Finset (Fin (2 * m)))) (hP : IsMatching P)
    (ord : Equiv.Perm (Fin m)) (flip : Fin m → Bool) (i : Fin (2 * m))
    (hne : (matchingEquiv hP (ord ⟨i.1 / 2, by omega⟩)).1.Nonempty) :
    mkMatchPerm P hP ord flip i =
      if (decide (i.1 % 2 = 0) != flip ⟨i.1 / 2, by omega⟩) = true then
        (matchingEquiv hP (ord ⟨i.1 / 2, by omega⟩)).1.min' hne
      else
        (matchingEquiv hP (ord ⟨i.1 / 2, by omega⟩)).1.max' hne := by
  rfl

/-- Fundamental even-step decomposition of `permWordSum`:
for any `f : Fin (2 * m) → Symp s`, pairing adjacent positions and summing over pair-flips gives
`permWordSum f = 2^m * ∑ P ∈ GoodMatchings f, (∏ e ∈ P, pairSign f e) * permWordSum (pairVec f ∘ matchingEquiv P)`. -/
theorem permWordSum_even {s m : ℕ} (f : Fin (2 * m) → Symp s) :
    permWordSum f =
      (2 : ℤ) ^ m * ∑ P ∈ (GoodMatchings f).attach,
        (∏ e ∈ P.1, pairSign f e) *
          permWordSum (fun r : Fin m =>
            pairVec f (matchingEquiv (Finset.mem_filter.mp P.2).2.1 r).1) := by
  -- Biject `Perm (Fin (2 * m))` with `Σ P : {P // IsMatching P}, (Fin m ≃ {e // e ∈ P}) × (Fin m → Bool)`:
  -- given `(P, ord, flip)`, pair `r` gets `(min e, max e)` if `flip r = false`, else `(max e, min e)`.
  let MatchSet : Finset (Finset (Finset (Fin (2 * m)))) := Finset.univ.filter IsMatching
  let mkPerm (P : {P // P ∈ MatchSet}) (ord : Equiv.Perm (Fin m)) (flip : Fin m → Bool) :
      Equiv.Perm (Fin (2 * m)) :=
    mkMatchPerm P.1 (Finset.mem_filter.mp P.2).2 ord flip
  -- Sum over `Perm (Fin (2 * m))` = sum over `(P, ord, flip)`!
  have hbij :
      permWordSum f =
      ∑ P ∈ MatchSet.attach, ∑ ord : Equiv.Perm (Fin m), ∑ flip : Fin m → Bool,
        wordSign ((List.finRange (2 * m)).map (f ∘ mkPerm P ord flip)) := by
    unfold permWordSum
    symm
    simp_rw [← Fintype.sum_prod_type']
    rw [← Finset.sum_product']
    refine Finset.sum_bij (fun q _ => mkPerm q.1 q.2.1 q.2.2)
      (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro q₁ _ q₂ _ heq
      -- Recover `P` as the image of `r ↦ {σ(2r), σ(2r+1)}`:
      have hpair_img : ∀ (P : {P // P ∈ MatchSet}) (ord : Equiv.Perm (Fin m)) (flip : Fin m → Bool)
          (r : Fin m),
          ({mkPerm P ord flip ⟨2 * r.1, by omega⟩,
            mkPerm P ord flip ⟨2 * r.1 + 1, by omega⟩} : Finset (Fin (2 * m))) =
          (matchingEquiv (Finset.mem_filter.mp P.2).2 (ord r)).1 := by
        intro P ord flip r
        have hP := (Finset.mem_filter.mp P.2).2
        let e := (matchingEquiv hP (ord r)).1
        rcases card_two_eq_pair_min_max (hP.1 e (matchingEquiv hP (ord r)).2) with ⟨hne, _, heq_e⟩
        have hdiv0 : (⟨(2 * r.1) / 2, by omega⟩ : Fin m) = r := Fin.ext (by dsimp; omega)
        have hdiv1 : (⟨(2 * r.1 + 1) / 2, by omega⟩ : Fin m) = r := Fin.ext (by dsimp; omega)
        have hmod0 : (2 * r.1) % 2 = 0 := by omega
        have hmod1 : (2 * r.1 + 1) % 2 = 1 := by omega
        have hne0 : (matchingEquiv hP (ord ⟨(2 * r.1) / 2, by omega⟩)).1.Nonempty := by
          rw [hdiv0]; exact hne
        have hne1 : (matchingEquiv hP (ord ⟨(2 * r.1 + 1) / 2, by omega⟩)).1.Nonempty := by
          rw [hdiv1]; exact hne
        have h0 : mkPerm P ord flip ⟨2 * r.1, by omega⟩ =
            if flip r then e.max' hne else e.min' hne := by
          change mkMatchPerm P.1 hP ord flip ⟨2 * r.1, by omega⟩ = _
          rw [mkMatchPerm_apply P.1 hP ord flip ⟨2 * r.1, by omega⟩ hne0]
          simp only [hdiv0, hmod0, decide_true, Bool.true_bne]
          cases flip r <;> rfl
        have h1 : mkPerm P ord flip ⟨2 * r.1 + 1, by omega⟩ =
            if flip r then e.min' hne else e.max' hne := by
          change mkMatchPerm P.1 hP ord flip ⟨2 * r.1 + 1, by omega⟩ = _
          rw [mkMatchPerm_apply P.1 hP ord flip ⟨2 * r.1 + 1, by omega⟩ hne1]
          simp only [hdiv1, hmod1, Nat.one_ne_zero, decide_false, Bool.false_bne]
          cases flip r <;> rfl
        change _ = e
        rw [heq_e, h0, h1]
        cases flip r
        · simp
        · ext x; simp [or_comm]
      have hPeq : q₁.1 = q₂.1 := by
        apply Subtype.ext
        have h1 : q₁.1.1 = Finset.univ.image (fun r : Fin m =>
            ({mkPerm q₁.1 q₁.2.1 q₁.2.2 ⟨2 * r.1, by omega⟩,
              mkPerm q₁.1 q₁.2.1 q₁.2.2 ⟨2 * r.1 + 1, by omega⟩} : Finset (Fin (2 * m)))) := by
          ext e
          simp only [Finset.mem_image, Finset.mem_univ, true_and, hpair_img]
          constructor
          · intro he
            let hP1 := (Finset.mem_filter.mp q₁.1.2).2
            refine ⟨q₁.2.1.symm ((matchingEquiv hP1).symm ⟨e, he⟩), ?_⟩
            simp
          · rintro ⟨r, rfl⟩; exact (matchingEquiv _ _).2
        have h2 : q₂.1.1 = Finset.univ.image (fun r : Fin m =>
            ({mkPerm q₂.1 q₂.2.1 q₂.2.2 ⟨2 * r.1, by omega⟩,
              mkPerm q₂.1 q₂.2.1 q₂.2.2 ⟨2 * r.1 + 1, by omega⟩} : Finset (Fin (2 * m)))) := by
          ext e
          simp only [Finset.mem_image, Finset.mem_univ, true_and, hpair_img]
          constructor
          · intro he
            let hP2 := (Finset.mem_filter.mp q₂.1.2).2
            refine ⟨q₂.2.1.symm ((matchingEquiv hP2).symm ⟨e, he⟩), ?_⟩
            simp
          · rintro ⟨r, rfl⟩; exact (matchingEquiv _ _).2
        rw [h1, h2, heq]
      rcases q₁ with ⟨P₁, ord₁, flip₁⟩
      rcases q₂ with ⟨P₂, ord₂, flip₂⟩
      dsimp at hPeq
      subst hPeq
      have hord : ord₁ = ord₂ := by
        ext r
        have h1 := hpair_img P₁ ord₁ flip₁ r
        have h2 := hpair_img P₁ ord₂ flip₂ r
        rw [heq] at h1
        have h3 := h1.symm.trans h2
        have h4 := (matchingEquiv (Finset.mem_filter.mp P₁.2).2).injective (Subtype.ext h3)
        exact congr_arg Fin.val h4
      subst hord
      have hflip : flip₁ = flip₂ := by
        ext r
        have hval := congr_arg (fun σ => σ ⟨2 * r.1, by omega⟩) heq
        have hP1 := (Finset.mem_filter.mp P₁.2).2
        let e := (matchingEquiv hP1 (ord₁ r)).1
        rcases card_two_eq_pair_min_max (hP1.1 e (matchingEquiv hP1 (ord₁ r)).2) with ⟨hne, hlt, _⟩
        have hdiv0 : (⟨(2 * r.1) / 2, by omega⟩ : Fin m) = r := Fin.ext (by dsimp; omega)
        have hmod0 : (2 * r.1) % 2 = 0 := by omega
        have hne0 : (matchingEquiv hP1 (ord₁ ⟨(2 * r.1) / 2, by omega⟩)).1.Nonempty := by
          rw [hdiv0]; exact hne
        have heval : ∀ (fl : Fin m → Bool),
            mkPerm P₁ ord₁ fl ⟨2 * r.1, by omega⟩ =
              if fl r then e.max' hne else e.min' hne := fun fl => by
          change mkMatchPerm P₁.1 hP1 ord₁ fl ⟨2 * r.1, by omega⟩ = _
          rw [mkMatchPerm_apply P₁.1 hP1 ord₁ fl ⟨2 * r.1, by omega⟩ hne0]
          simp only [hdiv0, hmod0, decide_true, Bool.true_bne]
          cases fl r <;> rfl
        rw [heval flip₁, heval flip₂] at hval
        cases hf1 : flip₁ r <;> cases hf2 : flip₂ r
        · rfl
        · simp [hf1, hf2] at hval
          exact absurd hval (ne_of_lt hlt)
        · simp [hf1, hf2] at hval
          exact absurd hval.symm (ne_of_lt hlt)
        · rfl
      subst hflip; rfl
    · intro σ _
      let pairOf (r : Fin m) : Finset (Fin (2 * m)) :=
        {σ ⟨2 * r.1, by omega⟩, σ ⟨2 * r.1 + 1, by omega⟩}
      let P : Finset (Finset (Fin (2 * m))) := Finset.univ.image pairOf
      have hP : IsMatching P := by
        refine ⟨?_, ?_, ?_⟩
        · intro e he
          rcases Finset.mem_image.mp he with ⟨r, _, rfl⟩
          refine Finset.card_pair ?_
          intro h
          have := congr_arg Fin.val (σ.injective h)
          dsimp at this; omega
        · intro e₁ h₁ e₂ h₂ hne
          rcases Finset.mem_image.mp h₁ with ⟨r₁, _, rfl⟩
          rcases Finset.mem_image.mp h₂ with ⟨r₂, _, rfl⟩
          have hrne : r₁ ≠ r₂ := fun h => hne (congr_arg pairOf h)
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          simp only [pairOf, Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
          rcases hx1 with rfl | rfl <;> rcases hx2 with h | h <;>
            (have := congr_arg Fin.val (σ.injective h); dsimp at this; exact hrne (Fin.ext (by omega)))
        · ext x
          simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
          let idx := σ.symm x
          refine ⟨pairOf ⟨idx.1 / 2, by omega⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
          simp only [pairOf, Finset.mem_insert, Finset.mem_singleton]
          by_cases hmod : idx.1 % 2 = 0
          · left; have : (⟨2 * (idx.1 / 2), by omega⟩ : Fin (2 * m)) = idx := Fin.ext (by dsimp; omega)
            rw [this]; exact (σ.apply_symm_apply x).symm
          · right; have : (⟨2 * (idx.1 / 2) + 1, by omega⟩ : Fin (2 * m)) = idx := Fin.ext (by dsimp; omega)
            rw [this]; exact (σ.apply_symm_apply x).symm
      have hPmem : P ∈ MatchSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP⟩
      let eP := matchingEquiv hP
      have hpairOf_inj : Function.Injective pairOf := by
        intro r₁ r₂ heq
        by_contra hne
        have hdisj : Disjoint (pairOf r₁) (pairOf r₂) := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          simp only [pairOf, Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
          rcases hx1 with rfl | rfl <;> rcases hx2 with h | h <;>
            (have := congr_arg Fin.val (σ.injective h); dsimp at this; exact hne (Fin.ext (by omega)))
        rw [heq, disjoint_self, Finset.bot_eq_empty] at hdisj
        exact Finset.insert_ne_empty _ _ hdisj
      let ordFun : Fin m → Fin m := fun r => eP.symm ⟨pairOf r, Finset.mem_image_of_mem _ (Finset.mem_univ r)⟩
      have hord_inj : Function.Injective ordFun := fun r₁ r₂ h =>
        hpairOf_inj (congr_arg Subtype.val (eP.symm.injective h))
      let ord : Equiv.Perm (Fin m) :=
        Equiv.ofBijective ordFun ((Fintype.bijective_iff_injective_and_card ordFun).mpr ⟨hord_inj, rfl⟩)
      let flip : Fin m → Bool := fun r => decide (σ ⟨2 * r.1 + 1, by omega⟩ < σ ⟨2 * r.1, by omega⟩)
      refine ⟨(⟨P, hPmem⟩, ord, flip), Finset.mem_product.mpr ⟨Finset.mem_attach _ _, Finset.mem_univ _⟩, ?_⟩
      ext i
      let r : Fin m := ⟨i.1 / 2, by omega⟩
      have he_eq : (eP (ord r)).1 = pairOf r := by
        simp [ord, ordFun]
      have hne0 : σ ⟨2 * r.1, by omega⟩ ≠ σ ⟨2 * r.1 + 1, by omega⟩ := fun h => by
        have := congr_arg Fin.val (σ.injective h); dsimp at this; omega
      have hmin : ∀ (hne : (pairOf r).Nonempty), (pairOf r).min' hne =
          min (σ ⟨2 * r.1, by omega⟩) (σ ⟨2 * r.1 + 1, by omega⟩) := fun hne => by
        apply le_antisymm
        · exact le_min (Finset.min'_le _ _ (by simp [pairOf])) (Finset.min'_le _ _ (by simp [pairOf]))
        · refine Finset.le_min' _ _ _ fun x hx => ?_
          simp only [pairOf, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact min_le_left _ _
          · exact min_le_right _ _
      have hmax : ∀ (hne : (pairOf r).Nonempty), (pairOf r).max' hne =
          max (σ ⟨2 * r.1, by omega⟩) (σ ⟨2 * r.1 + 1, by omega⟩) := fun hne => by
        apply le_antisymm
        · refine Finset.max'_le _ _ _ fun x hx => ?_
          simp only [pairOf, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact le_max_left _ _
          · exact le_max_right _ _
        · exact max_le (Finset.le_max' _ _ (by simp [pairOf])) (Finset.le_max' _ _ (by simp [pairOf]))
      have hmk : mkPerm ⟨P, hPmem⟩ ord flip i =
          if (decide (i.1 % 2 = 0) != flip r) = true then
            min (σ ⟨2 * r.1, by omega⟩) (σ ⟨2 * r.1 + 1, by omega⟩)
          else max (σ ⟨2 * r.1, by omega⟩) (σ ⟨2 * r.1 + 1, by omega⟩) := by
        have hsubst : ∀ (e : Finset (Fin (2 * m))) (h1 : e.Nonempty) (h2 : (pairOf r).Nonempty),
            e = pairOf r → e.min' h1 = (pairOf r).min' h2 ∧ e.max' h1 = (pairOf r).max' h2 := by
          intro e _ _ he; subst he; exact ⟨rfl, rfl⟩
        have hne_p : (pairOf r).Nonempty := Finset.insert_nonempty _ _
        have hne_e : (eP (ord r)).1.Nonempty := by rw [he_eq]; exact hne_p
        have hmk0 : mkPerm ⟨P, hPmem⟩ ord flip i =
            if (decide (i.1 % 2 = 0) != flip r) = true then (eP (ord r)).1.min' hne_e
            else (eP (ord r)).1.max' hne_e :=
          mkMatchPerm_apply P hP ord flip i hne_e
        rw [hmk0]
        by_cases hc : (decide (i.1 % 2 = 0) != flip r) = true
        · rw [if_pos hc, if_pos hc, (hsubst _ hne_e hne_p he_eq).1, hmin]
        · rw [if_neg hc, if_neg hc, (hsubst _ hne_e hne_p he_eq).2, hmax]
      rw [hmk]
      rcases lt_or_gt_of_ne hne0 with hlt | hgt
      · have hfl : flip r = false := by simp [flip, not_lt.mpr (le_of_lt hlt)]
        by_cases hm : i.1 % 2 = 0
        · have hi : i = ⟨2 * r.1, by omega⟩ := Fin.ext (by dsimp [r]; omega)
          simp [hfl, min_eq_left (le_of_lt hlt), hi]
        · have hi : i = ⟨2 * r.1 + 1, by omega⟩ := Fin.ext (by dsimp [r]; omega)
          simp [hfl, max_eq_right (le_of_lt hlt), hi]
      · have hfl : flip r = true := by simp [flip, hgt]
        by_cases hm : i.1 % 2 = 0
        · have hi : i = ⟨2 * r.1, by omega⟩ := Fin.ext (by dsimp [r]; omega)
          simp [hfl, max_eq_left (le_of_lt hgt), hi]
        · have hi : i = ⟨2 * r.1 + 1, by omega⟩ := Fin.ext (by dsimp [r]; omega)
          simp [hfl, min_eq_right (le_of_lt hgt), hi]
    · intro _ _; rfl
  rw [hbij]
  -- Evaluate the inner sum over `flip : Fin m → Bool` using `wordSign_flatten_pairs`!
  have hinner : ∀ (P : {P // P ∈ MatchSet}) (ord : Equiv.Perm (Fin m)),
      ∑ flip : Fin m → Bool, wordSign ((List.finRange (2 * m)).map (f ∘ mkPerm P ord flip)) =
        if ∀ e ∈ P.1, pairComm f e then
          (2 : ℤ) ^ m * (∏ e ∈ P.1, pairSign f e) *
            wordSign ((List.finRange m).map fun r =>
              pairVec f (matchingEquiv (Finset.mem_filter.mp P.2).2 (ord r)).1)
        else 0 := by
    intro P ord
    have hP := (Finset.mem_filter.mp P.2).2
    let eP := matchingEquiv hP
    have hterm : ∀ flip : Fin m → Bool,
        wordSign ((List.finRange (2 * m)).map (f ∘ mkPerm P ord flip)) =
          wordSign ((List.finRange m).map fun r => pairVec f (eP (ord r)).1) *
            ∏ r : Fin m,
              let e := (eP (ord r)).1
              have hne : e.Nonempty := Finset.card_pos.mp (by rw [hP.1 e (eP _).2]; omega)
              if flip r then wordSign [f (e.max' hne), f (e.min' hne)]
              else wordSign [f (e.min' hne), f (e.max' hne)] := by
      intro flip
      let a : Fin m → Symp s := fun r =>
        let e := (eP (ord r)).1
        have hne : e.Nonempty := Finset.card_pos.mp (by rw [hP.1 e (eP _).2]; omega)
        if flip r then f (e.max' hne) else f (e.min' hne)
      let b : Fin m → Symp s := fun r =>
        let e := (eP (ord r)).1
        have hne : e.Nonempty := Finset.card_pos.mp (by rw [hP.1 e (eP _).2]; omega)
        if flip r then f (e.min' hne) else f (e.max' hne)
      have hmap : ((List.finRange (2 * m)).map (f ∘ mkPerm P ord flip)) =
          (List.finRange (2 * m)).map fun i =>
            if i.1 % 2 = 0 then a ⟨i.1 / 2, by omega⟩ else b ⟨i.1 / 2, by omega⟩ := by
        apply List.map_congr_left
        intro i _
        have hne_i : (matchingEquiv hP (ord ⟨i.1 / 2, by omega⟩)).1.Nonempty :=
          Finset.card_pos.mp (by rw [hP.1 _ (matchingEquiv hP _).2]; omega)
        change f (mkMatchPerm P.1 hP ord flip i) = _
        rw [mkMatchPerm_apply P.1 hP ord flip i hne_i]
        dsimp only [a, b, eP]
        by_cases hm : i.1 % 2 = 0 <;> cases hf : flip ⟨i.1 / 2, by omega⟩ <;>
          simp only [hm, decide_true, decide_false, Bool.true_bne, Bool.false_bne,
            Bool.not_false, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      rw [hmap, wordSign_flatten_pairs]
      congr 1
      · congr 1
        apply List.map_congr_left
        intro r _
        let e := (eP (ord r)).1
        rcases card_two_eq_pair_min_max (hP.1 e (eP (ord r)).2) with ⟨hne, hlt, heq_e⟩
        have hpv : pairVec f e = f (e.min' hne) + f (e.max' hne) := by
          unfold pairVec
          conv_lhs => rw [heq_e]
          rw [Finset.sum_pair (ne_of_lt hlt)]
        rw [hpv]
        cases hf : flip r
        · simp [a, b, hf, e]
        · simp only [a, b, hf, ↓reduceIte, e]; exact add_comm _ _
      · refine Finset.prod_congr rfl fun r _ => ?_
        cases hf : flip r <;> simp [a, b, hf]
    simp_rw [hterm, ← Finset.mul_sum]
    -- Factor `∑ flip : Fin m → Bool, ∏ r, g r (flip r) = ∏ r, (g r false + g r true)`:
    let gTerm : Fin m → Bool → ℤ := fun r b =>
      let e := (eP (ord r)).1
      have hne : e.Nonempty := Finset.card_pos.mp (by rw [hP.1 e (eP _).2]; omega)
      if b then wordSign [f (e.max' hne), f (e.min' hne)]
      else wordSign [f (e.min' hne), f (e.max' hne)]
    have hprod_sum : (∑ flip : Fin m → Bool, ∏ r : Fin m, gTerm r (flip r)) =
        ∏ r : Fin m, ∑ b : Bool, gTerm r b := (Fintype.prod_sum gTerm).symm
    change wordSign _ * (∑ flip : Fin m → Bool, ∏ r : Fin m, gTerm r (flip r)) = _
    rw [hprod_sum]
    have hfactor :
        ∏ r : Fin m, ∑ b : Bool,
          (let e := (eP (ord r)).1
           have hne : e.Nonempty := Finset.card_pos.mp (by rw [hP.1 e (eP _).2]; omega)
           if b then wordSign [f (e.max' hne), f (e.min' hne)]
           else wordSign [f (e.min' hne), f (e.max' hne)]) =
        if ∀ e ∈ P.1, pairComm f e then (2 : ℤ) ^ m * ∏ e ∈ P.1, pairSign f e else 0 := by
      have hbool : ∀ r : Fin m,
          (∑ b : Bool,
            let e := (eP (ord r)).1
            have hne : e.Nonempty := Finset.card_pos.mp (by rw [hP.1 e (eP _).2]; omega)
            if b then wordSign [f (e.max' hne), f (e.min' hne)]
            else wordSign [f (e.min' hne), f (e.max' hne)]) =
          if pairComm f (eP (ord r)).1 then 2 * pairSign f (eP (ord r)).1 else 0 := by
        intro r
        let e := (eP (ord r)).1
        rcases card_two_eq_pair_min_max (hP.1 e (eP (ord r)).2) with ⟨hne, hlt, heq_e⟩
        simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
        rw [add_comm, wordSign_pair_add_swap]
        have hcomm_iff : pairComm f e ↔ omega (f (e.min' hne)) (f (e.max' hne)) = 0 := by
          constructor
          · intro h; exact h _ (Finset.min'_mem _ _) _ (Finset.max'_mem _ _)
          · intro h x hx y hy
            rw [heq_e] at hx hy
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
            rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
            · exact omega_self _
            · exact h
            · rw [omega_comm]; exact h
            · exact omega_self _
        by_cases hc : pairComm f e
        · rw [if_pos hc, if_pos (hcomm_iff.mp hc)]
          simp [pairSign, hne, e]
        · rw [if_neg hc, if_neg (mt hcomm_iff.mpr hc)]
      simp_rw [hbool]
      by_cases hall : ∀ e ∈ P.1, pairComm f e
      · rw [if_pos hall]
        have h1 : ∀ r : Fin m, (if pairComm f (eP (ord r)).1 then 2 * pairSign f (eP (ord r)).1 else 0) =
            2 * pairSign f (eP (ord r)).1 := fun r => if_pos (hall _ (eP _).2)
        simp_rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        congr 1
        rw [← Finset.prod_attach P.1]
        exact Fintype.prod_equiv (ord.trans eP) _ _ (fun _ => rfl)
      · rw [if_neg hall]
        push Not at hall
        rcases hall with ⟨e, heP, hnot⟩
        refine Finset.prod_eq_zero (Finset.mem_univ (ord.symm (eP.symm ⟨e, heP⟩))) ?_
        simp [hnot]
    rw [hfactor]
    split_ifs
    · ring
    · simp
  simp_rw [hinner]
  rw [Finset.mul_sum]
  -- Restrict sum over `MatchSet.attach` to `(GoodMatchings f).attach`!
  have hrestrict :
      ∑ P ∈ MatchSet.attach,
        ∑ ord : Equiv.Perm (Fin m),
          (if ∀ e ∈ P.1, pairComm f e then
            (2 : ℤ) ^ m * (∏ e ∈ P.1, pairSign f e) *
              wordSign ((List.finRange m).map fun r =>
                pairVec f (matchingEquiv (Finset.mem_filter.mp P.2).2 (ord r)).1)
          else 0) =
      ∑ P ∈ (GoodMatchings f).attach,
        (2 : ℤ) ^ m * ((∏ e ∈ P.1, pairSign f e) *
          permWordSum (fun r : Fin m =>
            pairVec f (matchingEquiv (Finset.mem_filter.mp P.2).2.1 r).1)) := by
    let F : Finset (Finset (Fin (2 * m))) → ℤ := fun P =>
      if h : IsMatching P ∧ ∀ e ∈ P, pairComm f e then
        (2 : ℤ) ^ m * ((∏ e ∈ P, pairSign f e) *
          permWordSum (fun r : Fin m => pairVec f (matchingEquiv h.1 r).1))
      else 0
    have hlhs :
        ∑ P ∈ MatchSet.attach,
          ∑ ord : Equiv.Perm (Fin m),
            (if ∀ e ∈ P.1, pairComm f e then
              (2 : ℤ) ^ m * (∏ e ∈ P.1, pairSign f e) *
                wordSign ((List.finRange m).map fun r =>
                  pairVec f (matchingEquiv (Finset.mem_filter.mp P.2).2 (ord r)).1)
            else 0) =
        ∑ P ∈ MatchSet, F P := by
      rw [← Finset.sum_attach MatchSet F]
      refine Finset.sum_congr rfl fun P _ => ?_
      have hPm : IsMatching P.1 := (Finset.mem_filter.mp P.2).2
      by_cases hc : ∀ e ∈ P.1, pairComm f e
      · simp only [F, dif_pos (And.intro hPm hc), if_pos hc, permWordSum, Finset.mul_sum, mul_assoc]
        rfl
      · simp only [F, dif_neg (fun h : IsMatching P.1 ∧ ∀ e ∈ P.1, pairComm f e => hc h.2),
          if_neg hc, Finset.sum_const_zero]
    have hrhs :
        ∑ P ∈ (GoodMatchings f).attach,
          (2 : ℤ) ^ m * ((∏ e ∈ P.1, pairSign f e) *
            permWordSum (fun r : Fin m =>
              pairVec f (matchingEquiv (Finset.mem_filter.mp P.2).2.1 r).1)) =
        ∑ P ∈ GoodMatchings f, F P := by
      rw [← Finset.sum_attach (GoodMatchings f) F]
      refine Finset.sum_congr rfl fun P _ => ?_
      have hPg := (Finset.mem_filter.mp P.2).2
      simp only [F, dif_pos hPg]
    rw [hlhs, hrhs]
    symm
    refine Finset.sum_subset (fun P hP => by
      simp only [GoodMatchings, MatchSet, Finset.mem_filter, Finset.mem_univ, true_and] at hP ⊢
      exact hP.1) fun P hPM hnot => ?_
    simp only [MatchSet, GoodMatchings, Finset.mem_filter, Finset.mem_univ, true_and] at hPM hnot
    simp only [F, dif_neg hnot]
  exact hrestrict

/-- Universal 2-adic divisibility: `2 ^ (v2Fact k) ∣ permWordSum f` for EVERY `k` and `f`. -/
theorem two_pow_v2Fact_dvd_permWordSum {s : ℕ} :
    ∀ (k : ℕ) (f : Fin k → Symp s), ((2 : ℤ) ^ v2Fact k) ∣ permWordSum f := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
      intro f
      by_cases hk0 : k = 0
      · subst hk0; simp [v2Fact]
      · by_cases hmod : k % 2 = 0
        · obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m := ⟨k / 2, by omega⟩
          rw [v2Fact_even, pow_add, permWordSum_even]
          refine mul_dvd_mul_left _ (Finset.dvd_sum fun P _ => ?_)
          refine dvd_mul_of_dvd_right (ih m (by omega) _) _
        · -- Odd `k = 2 * m + 1`: split by the last element `x = σ (Fin.last (2*m))`.
          obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m + 1 := ⟨k / 2, by omega⟩
          rw [v2Fact_odd, ← v2Fact_even]
          have hsplit : permWordSum f =
              ∑ x : Fin (2 * m + 1),
                signInt (dot2 (f x).1 (∑ y ∈ Finset.univ.erase x, (f y).2)) *
                  permWordSum (f ∘ x.succAbove) := by
            unfold permWordSum
            simp_rw [Finset.mul_sum]
            rw [← Fintype.sum_prod_type']
            let mkP (p : Fin (2 * m + 1) × Equiv.Perm (Fin (2 * m))) :
                Equiv.Perm (Fin (2 * m + 1)) :=
              let toF : Fin (2 * m + 1) → Fin (2 * m + 1) :=
                Fin.lastCases p.1 (fun r => p.1.succAbove (p.2 r))
              have hinj : Function.Injective toF := by
                intro i₁ i₂
                refine Fin.lastCases ?_ ?_ i₁ <;> refine Fin.lastCases ?_ ?_ i₂
                · intro _; rfl
                · intro r₂ heq
                  simp only [toF, Fin.lastCases_last, Fin.lastCases_castSucc] at heq
                  exact (Fin.succAbove_ne p.1 (p.2 r₂) heq.symm).elim
                · intro r₁ heq
                  simp only [toF, Fin.lastCases_last, Fin.lastCases_castSucc] at heq
                  exact (Fin.succAbove_ne p.1 (p.2 r₁) heq).elim
                · intro r₁ r₂ heq
                  simp only [toF, Fin.lastCases_castSucc] at heq
                  exact congr_arg Fin.castSucc (p.2.injective (Fin.succAbove_right_injective heq))
              Equiv.ofBijective toF
                ((Fintype.bijective_iff_injective_and_card toF).mpr ⟨hinj, rfl⟩)
            symm
            refine Finset.sum_bij (fun p _ => mkP p) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
            · intro p₁ _ p₂ _ heq
              have hx : p₁.1 = p₂.1 := by
                have := congr_arg (fun σ => σ (Fin.last (2 * m))) heq
                simpa [mkP] using this
              rcases p₁ with ⟨x₁, τ₁⟩
              rcases p₂ with ⟨x₂, τ₂⟩
              dsimp at hx; subst hx
              congr 1
              ext r
              have := congr_arg (fun σ => σ r.castSucc) heq
              simp only [mkP, Equiv.ofBijective_apply, Fin.lastCases_castSucc] at this
              exact congr_arg Fin.val (Fin.succAbove_right_injective this)
            · intro σ _
              let x := σ (Fin.last (2 * m))
              have hne : ∀ r : Fin (2 * m), σ r.castSucc ≠ x := fun r h =>
                Fin.castSucc_ne_last r (σ.injective h)
              have hex : ∀ r : Fin (2 * m), ∃ j : Fin (2 * m), x.succAbove j = σ r.castSucc :=
                fun r => Fin.exists_succAbove_eq (hne r)
              let τFun : Fin (2 * m) → Fin (2 * m) := fun r => Classical.choose (hex r)
              have hτ_spec : ∀ r : Fin (2 * m), x.succAbove (τFun r) = σ r.castSucc :=
                fun r => Classical.choose_spec (hex r)
              have hτ_inj : Function.Injective τFun := by
                intro r₁ r₂ h
                have h1 : σ r₁.castSucc = σ r₂.castSucc := by
                  rw [← hτ_spec r₁, ← hτ_spec r₂, h]
                exact Fin.castSucc_injective _ (σ.injective h1)
              let τ : Equiv.Perm (Fin (2 * m)) :=
                Equiv.ofBijective τFun ((Fintype.bijective_iff_injective_and_card τFun).mpr ⟨hτ_inj, rfl⟩)
              refine ⟨(x, τ), Finset.mem_univ _, ?_⟩
              ext i
              refine Fin.lastCases ?_ ?_ i
              · simp [mkP, x]
              · intro r
                simp only [mkP, Equiv.ofBijective_apply, Fin.lastCases_castSucc, τ]
                exact congr_arg Fin.val (hτ_spec r)
            · intro ⟨x, τ⟩ _
              have hlist :
                  (List.finRange (2 * m + 1)).map (f ∘ mkP (x, τ)) =
                  ((List.finRange (2 * m)).map (f ∘ x.succAbove ∘ τ)) ++ [f x] := by
                rw [List.finRange_succ_last, List.map_append, List.map_singleton, List.map_map]
                congr 1
                · apply List.map_congr_left
                  intro r _; simp [mkP]
                · simp [mkP]
              rw [hlist, wordSign_append, wordSign_singleton, mul_one]
              simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
              congr 2
              have hlist_sum :
                  (((List.finRange (2 * m)).map (f ∘ x.succAbove ∘ τ)).map Prod.snd).sum =
                  ∑ r : Fin (2 * m), (f (x.succAbove (τ r))).2 := by
                rw [List.map_map]
                simpa [Function.comp_def] using
                  (Fin.sum_univ_def (fun r : Fin (2 * m) => (f (x.succAbove (τ r))).2)).symm
              rw [hlist_sum]
              congr 1
              symm
              calc ∑ r : Fin (2 * m), (f (x.succAbove (τ r))).2
                  = ∑ r : Fin (2 * m), (f (x.succAbove r)).2 :=
                      Fintype.sum_equiv τ _ _ (fun _ => rfl)
                _ = ∑ y ∈ Finset.univ.erase x, (f y).2 := by
                      refine Finset.sum_bij (fun r _ => x.succAbove r) ?_ ?_ ?_ (fun _ _ => rfl)
                      · intro r _; exact Finset.mem_erase.mpr ⟨Fin.succAbove_ne x r, Finset.mem_univ _⟩
                      · intro r₁ _ r₂ _ h; exact Fin.succAbove_right_injective h
                      · intro y hy
                        have hne : y ≠ x := (Finset.mem_erase.mp hy).1
                        rcases Fin.exists_succAbove_eq hne with ⟨r, hr⟩
                        exact ⟨r, Finset.mem_univ _, hr⟩
          rw [hsplit]
          refine Finset.dvd_sum fun x _ => ?_
          exact dvd_mul_of_dvd_right (ih (2 * m) (by omega) (f ∘ x.succAbove)) _

/-- Recursive count of good complete binary trees of height `h` on `2 ^ h` leaves. -/
noncomputable def goodTreeCount {s : ℕ} : ∀ (h : ℕ), (Fin (2 ^ h) → Symp s) → ℕ
  | 0, _ => 1
  | h + 1, f =>
      ∑ P ∈ (GoodMatchings (m := 2 ^ h) (fun i : Fin (2 * 2 ^ h) => f ⟨i.1, by rw [pow_succ']; exact i.2⟩)).attach,
        goodTreeCount h (fun r : Fin (2 ^ h) =>
          pairVec (fun i : Fin (2 * 2 ^ h) => f ⟨i.1, by rw [pow_succ']; exact i.2⟩)
            (matchingEquiv (Finset.mem_filter.mp P.2).2.1 r).1)

/-- Exact power-of-2 parity: `permWordSum f = 2^(2^h - 1) * z` with `z % 2 = goodTreeCount h f % 2`. -/
theorem permWordSum_pow_two_mod_two {s : ℕ} :
    ∀ (h : ℕ) (f : Fin (2 ^ h) → Symp s),
      ∃ z : ℤ, permWordSum f = (2 : ℤ) ^ (2 ^ h - 1) * z ∧ z % 2 = (goodTreeCount h f : ℤ) % 2
  | 0, f => by
      refine ⟨1, ?_, by simp [goodTreeCount]⟩
      simp [permWordSum, List.finRange_succ, wordSign, dot2_zero_left]
  | h + 1, f => by
      let f' : Fin (2 * 2 ^ h) → Symp s := fun i => f ⟨i.1, by rw [pow_succ']; exact i.2⟩
      have heq_sum : permWordSum f = permWordSum f' := by
        let e : Fin (2 * 2 ^ h) ≃ Fin (2 ^ (h + 1)) := finCongr (pow_succ' 2 h).symm
        unfold permWordSum
        symm
        refine Fintype.sum_equiv (Equiv.permCongr e) _ _ fun σ => ?_
        congr 1
        apply List.ext_getElem
        · simp [pow_succ']
        · intro i h1 h2
          simp only [List.getElem_map, List.getElem_finRange, Function.comp_apply, f']
          congr 1
      rw [heq_sum, permWordSum_even f']
      have hterm : ∀ P ∈ (GoodMatchings f').attach,
          ∃ z : ℤ,
            (∏ e ∈ P.1, pairSign f' e) *
              permWordSum (fun r : Fin (2 ^ h) =>
                pairVec f' (matchingEquiv (Finset.mem_filter.mp P.2).2.1 r).1) =
            (2 : ℤ) ^ (2 ^ h - 1) * z ∧
            z % 2 = (goodTreeCount h (fun r : Fin (2 ^ h) =>
              pairVec f' (matchingEquiv (Finset.mem_filter.mp P.2).2.1 r).1) : ℤ) % 2 := by
        intro P _
        rcases permWordSum_pow_two_mod_two h (fun r : Fin (2 ^ h) =>
          pairVec f' (matchingEquiv (Finset.mem_filter.mp P.2).2.1 r).1) with ⟨z₀, hz₀, hmod₀⟩
        let sgn : ℤ := ∏ e ∈ P.1, pairSign f' e
        have hsgn : sgn = 1 ∨ sgn = -1 := by
          have : ∀ (S : Finset (Finset (Fin (2 * 2 ^ h)))),
              (∏ e ∈ S, pairSign f' e) = 1 ∨ (∏ e ∈ S, pairSign f' e) = -1 := by
            intro S
            induction S using Finset.induction_on with
            | empty => left; simp
            | insert a S ha ih =>
                rw [Finset.prod_insert ha]
                rcases pairSign_abs_one f' a with h1 | h1 <;> rcases ih with h2 | h2 <;> simp [h1, h2]
          exact this P.1
        refine ⟨sgn * z₀, ?_, ?_⟩
        · rw [hz₀]; ring
        · rcases hsgn with h1 | h1
          · rw [h1, one_mul, hmod₀]
          · rw [h1, neg_one_mul]
            omega
      choose zP hzP hmodP using hterm
      refine ⟨∑ P ∈ (GoodMatchings f').attach.attach, zP P.1 P.2, ?_, ?_⟩
      · have hpow : (2 : ℤ) ^ (2 ^ (h + 1) - 1) = (2 : ℤ) ^ (2 ^ h) * (2 : ℤ) ^ (2 ^ h - 1) := by
          rw [← pow_add]
          congr 1
          have h1 : 1 ≤ 2 ^ h := Nat.one_le_pow h 2 (by norm_num)
          rw [pow_succ']
          omega
        rw [hpow, mul_assoc]
        congr 1
        rw [← Finset.sum_attach (GoodMatchings f').attach, Finset.mul_sum]
        refine Finset.sum_congr rfl fun P _ => hzP P.1 P.2
      · rw [goodTreeCount, Nat.cast_sum, ← Finset.sum_attach (GoodMatchings f').attach]
        conv_lhs => rw [Finset.sum_int_mod]
        conv_rhs => rw [Finset.sum_int_mod]
        congr 1
        refine Finset.sum_congr rfl fun P _ => hmodP P.1 P.2

/-- Standard involution parity lemma on a `Finset`:
if `ι` is an involution on `S` preserving `val`, then `∑ x ∈ S, val x ≡ ∑ x ∈ S.filter (ι x = x), val x [MOD 2]`. -/
lemma sum_mod_two_eq_sum_fixed_points {α : Type*} [DecidableEq α]
    (S : Finset α) (ι : α → α) (val : α → ℕ)
    (hmem : ∀ x ∈ S, ι x ∈ S) (hinv : ∀ x ∈ S, ι (ι x) = x) (hval : ∀ x ∈ S, val (ι x) = val x) :
    (∑ x ∈ S, val x) % 2 = (∑ x ∈ S.filter (fun x => ι x = x), val x) % 2 := by
  have hsplit : ∑ x ∈ S, val x =
      (∑ x ∈ S.filter (fun x => ι x = x), val x) +
      (∑ x ∈ S.filter (fun x => ι x ≠ x), val x) :=
    (Finset.sum_filter_add_sum_filter_not S (fun x => ι x = x) val).symm
  rw [hsplit]
  have heven : Even (∑ x ∈ S.filter (fun x => ι x ≠ x), val x) := by
    let T := S.filter (fun x => ι x ≠ x)
    have hTmem : ∀ x ∈ T, ι x ∈ T := fun x hx => by
      simp only [T, Finset.mem_filter] at hx ⊢
      exact ⟨hmem x hx.1, fun h => hx.2 (by rw [hinv x hx.1] at h; exact h.symm)⟩
    have hgen : ∀ (n : ℕ) (U : Finset α), U.card = n →
        (∀ x ∈ U, ι x ∈ U) → (∀ x ∈ U, ι (ι x) = x) → (∀ x ∈ U, ι x ≠ x) →
        (∀ x ∈ U, val (ι x) = val x) → Even (∑ x ∈ U, val x) := by
      intro n
      induction n using Nat.strong_induction_on with
      | h n ih =>
          intro U hUn hm hi hne hv
          by_cases hU : U = ∅
          · subst hU; simp
          · rcases Finset.nonempty_iff_ne_empty.mpr hU with ⟨a, ha⟩
            let b := ι a
            have hb : b ∈ U := hm a ha
            have hab : a ≠ b := (hne a ha).symm
            let U' := (U.erase a).erase b
            have hU'card : U'.card < n := by
              have h1 : b ∈ U.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
              rw [Finset.card_erase_of_mem h1, Finset.card_erase_of_mem ha]
              have hpos : 2 ≤ U.card := by
                have hsub : ({a, b} : Finset α) ⊆ U := by
                  intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
                have := Finset.card_le_card hsub
                rw [Finset.card_pair hab] at this
                exact this
              omega
            have hsum_U : ∑ x ∈ U, val x = val a + val b + ∑ x ∈ U', val x := by
              have h1 : b ∈ U.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
              rw [← Finset.add_sum_erase U val ha, ← Finset.add_sum_erase (U.erase a) val h1,
                add_assoc]
            rw [hsum_U, show val b = val a from hv a ha]
            have hih : Even (∑ x ∈ U', val x) := by
              refine ih U'.card hU'card U' rfl ?_ ?_ ?_ ?_
              · intro x hx
                simp only [U', Finset.mem_erase] at hx ⊢
                refine ⟨fun h => hx.2.1 (by rw [← hi x hx.2.2, h, hi a ha]),
                  fun h => hx.1 (by rw [← hi x hx.2.2, h]), hm x hx.2.2⟩
              · intro x hx
                exact hi x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))
              · intro x hx
                exact hne x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))
              · intro x hx
                exact hv x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))
            rcases hih with ⟨k, hk⟩
            exact ⟨val a + k, by omega⟩
    exact hgen T.card T rfl hTmem
      (fun x hx => hinv x (Finset.mem_filter.mp hx).1)
      (fun x hx => (Finset.mem_filter.mp hx).2)
      (fun x hx => hval x (Finset.mem_filter.mp hx).1)
  rcases heven with ⟨k, hk⟩
  omega

/-- `goodTreeCount` depends only on the `omega` Gram matrix (and is invariant under relabeling). -/
theorem goodTreeCount_congr_equiv {s : ℕ} :
    ∀ (h : ℕ) (f g : Fin (2 ^ h) → Symp s) (τ : Equiv.Perm (Fin (2 ^ h))),
      (∀ x y, omega (f (τ x)) (f (τ y)) = omega (g x) (g y)) →
      goodTreeCount h f = goodTreeCount h g
  | 0, _, _, _, _ => rfl
  | h + 1, f, g, τ, hω => by
      let eC : Fin (2 * 2 ^ h) ≃ Fin (2 ^ (h + 1)) := finCongr (pow_succ' 2 h).symm
      let f' : Fin (2 * 2 ^ h) → Symp s := fun i => f (eC i)
      let g' : Fin (2 * 2 ^ h) → Symp s := fun i => g (eC i)
      let τ' : Equiv.Perm (Fin (2 * 2 ^ h)) := eC.trans (τ.trans eC.symm)
      have hω' : ∀ x y : Fin (2 * 2 ^ h), omega (f' (τ' x)) (f' (τ' y)) = omega (g' x) (g' y) := by
        intro x y
        simpa [f', g', τ', eC] using hω (eC x) (eC y)
      simp only [goodTreeCount]
      -- Biject `GoodMatchings g'` with `GoodMatchings f'` via `P ↦ P.image (Finset.image τ')`.
      let mapM (P : Finset (Finset (Fin (2 * 2 ^ h)))) : Finset (Finset (Fin (2 * 2 ^ h))) :=
        P.image (Finset.image τ')
      have hmapM_good : ∀ P ∈ GoodMatchings g', mapM P ∈ GoodMatchings f' := by
        intro P hP
        simp only [GoodMatchings, Finset.mem_filter, Finset.mem_univ, true_and] at hP ⊢
        refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
        · intro e he
          rcases Finset.mem_image.mp he with ⟨e₀, he₀, rfl⟩
          rw [Finset.card_image_of_injective _ τ'.injective, hP.1.1 e₀ he₀]
        · intro e₁ h₁ e₂ h₂ hne
          rcases Finset.mem_image.mp h₁ with ⟨a₁, ha₁, rfl⟩
          rcases Finset.mem_image.mp h₂ with ⟨a₂, ha₂, rfl⟩
          have hane : a₁ ≠ a₂ := fun h => hne (congr_arg (Finset.image τ') h)
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          rcases Finset.mem_image.mp hx1 with ⟨y₁, hy₁, rfl⟩
          rcases Finset.mem_image.mp hx2 with ⟨y₂, hy₂, heq⟩
          have : y₁ = y₂ := τ'.injective heq.symm
          exact Finset.disjoint_left.mp (hP.1.2.1 a₁ ha₁ a₂ ha₂ hane) hy₁ (this ▸ hy₂)
        · ext x
          simp only [Finset.mem_biUnion, id_eq, mapM, Finset.mem_image, Finset.mem_univ, iff_true]
          have hx : τ'.symm x ∈ P.biUnion id := by rw [hP.1.2.2]; exact Finset.mem_univ _
          rcases Finset.mem_biUnion.mp hx with ⟨e₀, he₀, hy⟩
          exact ⟨e₀.image τ', ⟨e₀, he₀, rfl⟩, Finset.mem_image.mpr ⟨τ'.symm x, hy, τ'.apply_symm_apply x⟩⟩
        · intro e he x hx y hy
          rcases Finset.mem_image.mp he with ⟨e₀, he₀, rfl⟩
          rcases Finset.mem_image.mp hx with ⟨x₀, hx₀, rfl⟩
          rcases Finset.mem_image.mp hy with ⟨y₀, hy₀, rfl⟩
          rw [hω' x₀ y₀]
          exact hP.2 e₀ he₀ x₀ hx₀ y₀ hy₀
      symm
      refine Finset.sum_bij (fun P _ => ⟨mapM P.1, hmapM_good P.1 P.2⟩)
        (fun _ _ => Finset.mem_attach _ _) ?_ ?_ ?_
      · intro P₁ _ P₂ _ heq
        apply Subtype.ext
        have h1 : mapM P₁.1 = mapM P₂.1 := congr_arg Subtype.val heq
        ext e
        have hmem : e.image τ' ∈ mapM P₁.1 ↔ e.image τ' ∈ mapM P₂.1 := by rw [h1]
        have hinj : Function.Injective (Finset.image τ') := fun a b hab => by
          ext x
          have : τ' x ∈ a.image τ' ↔ τ' x ∈ b.image τ' := by rw [hab]
          simpa [Finset.mem_image, τ'.injective.eq_iff] using this
        simpa [mapM, Finset.mem_image, hinj.eq_iff] using hmem
      · intro Q _
        let P := Q.1.image (Finset.image τ'.symm)
        have hPQ : mapM P = Q.1 := by
          ext e
          simp only [mapM, P, Finset.mem_image]
          constructor
          · rintro ⟨_, ⟨e', he', rfl⟩, rfl⟩
            have : (e'.image τ'.symm).image τ' = e' := by
              ext x; simp [Finset.mem_image]
            rwa [this]
          · intro he
            refine ⟨e.image τ'.symm, ⟨e, he, rfl⟩, ?_⟩
            ext x; simp [Finset.mem_image]
        have hPg : P ∈ GoodMatchings g' := by
          have hQ := (Finset.mem_filter.mp Q.2).2
          simp only [GoodMatchings, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
          · intro e he
            rcases Finset.mem_image.mp he with ⟨e₀, he₀, rfl⟩
            rw [Finset.card_image_of_injective _ τ'.symm.injective, hQ.1.1 e₀ he₀]
          · intro e₁ h₁ e₂ h₂ hne
            rcases Finset.mem_image.mp h₁ with ⟨a₁, ha₁, rfl⟩
            rcases Finset.mem_image.mp h₂ with ⟨a₂, ha₂, rfl⟩
            have hane : a₁ ≠ a₂ := fun h => hne (congr_arg (Finset.image τ'.symm) h)
            rw [Finset.disjoint_left]
            intro x hx1 hx2
            rcases Finset.mem_image.mp hx1 with ⟨y₁, hy₁, rfl⟩
            rcases Finset.mem_image.mp hx2 with ⟨y₂, hy₂, heq⟩
            have : y₁ = y₂ := τ'.symm.injective heq.symm
            exact Finset.disjoint_left.mp (hQ.1.2.1 a₁ ha₁ a₂ ha₂ hane) hy₁ (this ▸ hy₂)
          · ext x
            simp only [Finset.mem_biUnion, id_eq, P, Finset.mem_image, Finset.mem_univ, iff_true]
            have hx : τ' x ∈ Q.1.biUnion id := by rw [hQ.1.2.2]; exact Finset.mem_univ _
            rcases Finset.mem_biUnion.mp hx with ⟨e₀, he₀, hy⟩
            exact ⟨e₀.image τ'.symm, ⟨e₀, he₀, rfl⟩, Finset.mem_image.mpr ⟨τ' x, hy, τ'.symm_apply_apply x⟩⟩
          · intro e he x hx y hy
            rcases Finset.mem_image.mp he with ⟨e₀, he₀, rfl⟩
            rcases Finset.mem_image.mp hx with ⟨x₀, hx₀, rfl⟩
            rcases Finset.mem_image.mp hy with ⟨y₀, hy₀, rfl⟩
            rw [← hω' (τ'.symm x₀) (τ'.symm y₀), τ'.apply_symm_apply, τ'.apply_symm_apply]
            exact hQ.2 e₀ he₀ x₀ hx₀ y₀ hy₀
        exact ⟨⟨P, hPg⟩, Finset.mem_attach _ _, Subtype.ext hPQ⟩
      · intro P _
        let eP := matchingEquiv (Finset.mem_filter.mp P.2).2.1
        let eQ := matchingEquiv (Finset.mem_filter.mp (hmapM_good P.1 P.2)).2.1
        let emb : {e // e ∈ P.1} ≃ {e // e ∈ mapM P.1} :=
          { toFun := fun e => ⟨e.1.image τ', Finset.mem_image_of_mem _ e.2⟩
            invFun := fun e => ⟨e.1.image τ'.symm, by
              rcases Finset.mem_image.mp e.2 with ⟨e₀, he₀, heq⟩
              have : e.1.image τ'.symm = e₀ := by
                rw [← heq]; ext x; simp [Finset.mem_image]
              rwa [this]⟩
            left_inv := fun e => by ext x; simp [Finset.mem_image]
            right_inv := fun e => by ext x; simp [Finset.mem_image] }
        let σ : Equiv.Perm (Fin (2 ^ h)) := eP.trans (emb.trans eQ.symm)
        symm
        refine goodTreeCount_congr_equiv h _ _ σ fun r₁ r₂ => ?_
        have h1 : (eQ (σ r₁)).1 = (eP r₁).1.image τ' := by simp [σ, emb]
        have h2 : (eQ (σ r₂)).1 = (eP r₂).1.image τ' := by simp [σ, emb]
        rw [h1, h2]
        simp only [pairVec, Finset.sum_image (fun a _ b _ hab => τ'.injective hab),
          omega_sum_left, omega_sum_right]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => hω' y x

/-- Twin-swap involution on `GoodMatchings f` fixing a partial matching `P₀`:
if `x ≠ y` are unmatched twins relative to `P₀`, then modulo 2 we may force `{x, y}` into the matching. -/
theorem twin_swap_mod_two {s h : ℕ} (f : Fin (2 * 2 ^ h) → Symp s)
    (P₀ : Finset (Finset (Fin (2 * 2 ^ h))))
    (x y : Fin (2 * 2 ^ h)) (hxy : x ≠ y)
    (hx0 : x ∉ P₀.biUnion id) (hy0 : y ∉ P₀.biUnion id)
    (hωxy : omega (f x) (f y) = 0)
    (hωP0 : ∀ e ∈ P₀, omega (f x) (pairVec f e) = omega (f y) (pairVec f e))
    (hωrest : ∀ z : Fin (2 * 2 ^ h), z ∉ P₀.biUnion id → z ≠ x → z ≠ y →
      omega (f x) (f z) = omega (f y) (f z)) :
    (∑ P ∈ ((GoodMatchings f).filter (fun P => P₀ ⊆ P)).attach,
        goodTreeCount h (fun r => pairVec f
          (matchingEquiv (Finset.mem_filter.mp (Finset.mem_filter.mp P.2).1).2.1 r).1)) % 2 =
    (∑ P ∈ ((GoodMatchings f).filter (fun P => insert {x, y} P₀ ⊆ P)).attach,
        goodTreeCount h (fun r => pairVec f
          (matchingEquiv (Finset.mem_filter.mp (Finset.mem_filter.mp P.2).1).2.1 r).1)) % 2 := by
  let S := (GoodMatchings f).filter (fun P => P₀ ⊆ P)
  let sw : Equiv.Perm (Fin (2 * 2 ^ h)) := Equiv.swap x y
  let ι : Finset (Finset (Fin (2 * 2 ^ h))) → Finset (Finset (Fin (2 * 2 ^ h))) :=
    fun P => P.image (Finset.image sw)
  let val : Finset (Finset (Fin (2 * 2 ^ h))) → ℕ := fun P =>
    if hP : IsMatching P then
      goodTreeCount h (fun r => pairVec f (matchingEquiv hP r).1)
    else 0
  have hlhs :
      ∑ P ∈ S.attach,
        goodTreeCount h (fun r => pairVec f
          (matchingEquiv (Finset.mem_filter.mp (Finset.mem_filter.mp P.2).1).2.1 r).1) =
      ∑ P ∈ S, val P := by
    rw [← Finset.sum_attach S val]
    refine Finset.sum_congr rfl fun P _ => ?_
    have hP : IsMatching P.1 := (Finset.mem_filter.mp (Finset.mem_filter.mp P.2).1).2.1
    simp only [val, dif_pos hP]
  have hrhs :
      ∑ P ∈ ((GoodMatchings f).filter (fun P => insert {x, y} P₀ ⊆ P)).attach,
        goodTreeCount h (fun r => pairVec f
          (matchingEquiv (Finset.mem_filter.mp (Finset.mem_filter.mp P.2).1).2.1 r).1) =
      ∑ P ∈ S.filter (fun P => ι P = P), val P := by
    have hfilt : S.filter (fun P => ι P = P) =
        (GoodMatchings f).filter (fun P => insert {x, y} P₀ ⊆ P) := by
      ext P
      simp only [S, Finset.mem_filter]
      constructor
      · rintro ⟨⟨hPg, hP0⟩, hfix⟩
        refine ⟨hPg, Finset.insert_subset_iff.mpr ⟨?_, hP0⟩⟩
        have hPm := (Finset.mem_filter.mp hPg).2.1
        have hxU : x ∈ P.biUnion id := by rw [hPm.2.2]; exact Finset.mem_univ _
        rcases Finset.mem_biUnion.mp hxU with ⟨e, heP, hxe⟩
        -- Since `ι P = P`, `e.image sw ∈ P`. If `y ∉ e`, then `e.image sw ≠ e` and `e` intersects `e.image sw`?
        -- Wait: if `e = {x, u}` with `u ≠ y`, then `e.image sw = {y, u}`, which shares `u` with `e`!
        -- By disjointness of distinct edges in `P`, `e.image sw = e`, forcing `y ∈ e`, hence `e = {x, y}`!
        rcases card_two_eq_pair_min_max (hPm.1 e heP) with ⟨hne, hlt, heq_e⟩
        have he_sw : e.image sw ∈ P := by
          rw [← hfix]; exact Finset.mem_image_of_mem _ heP
        by_cases hye : y ∈ e
        · have hsub : ({x, y} : Finset _) ⊆ e := by
            intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption
          have hcard : ({x, y} : Finset _).card = 2 := Finset.card_pair hxy
          have : ({x, y} : Finset _) = e := Finset.eq_of_subset_of_card_le hsub (by rw [hPm.1 e heP, hcard])
          rwa [this]
        · exfalso
          -- `e` contains `x` and some `u ∉ {x, y}`:
          have hex_u : ∃ u ∈ e, u ≠ x ∧ u ≠ y := by
            have h1 : e.min' hne ≠ e.max' hne := ne_of_lt hlt
            by_cases hxm : e.min' hne = x
            · exact ⟨e.max' hne, Finset.max'_mem _ _, fun h => h1 (hxm.trans h.symm),
                fun h => hye (h ▸ Finset.max'_mem _ _)⟩
            · exact ⟨e.min' hne, Finset.min'_mem _ _, hxm,
                fun h => hye (h ▸ Finset.min'_mem _ _)⟩
          rcases hex_u with ⟨u, hue, hux, huy⟩
          have hu_sw : u ∈ e.image sw :=
            Finset.mem_image.mpr ⟨u, hue, Equiv.swap_apply_of_ne_of_ne hux huy⟩
          have hne_e : e.image sw ≠ e := by
            intro h
            have hy_in : y ∈ e.image sw := Finset.mem_image.mpr ⟨x, hxe, Equiv.swap_apply_left x y⟩
            rw [h] at hy_in
            exact hye hy_in
          exact Finset.disjoint_left.mp (hPm.2.1 _ he_sw _ heP hne_e) hu_sw hue
      · rintro ⟨hPg, hins⟩
        have hxyP : {x, y} ∈ P := (Finset.insert_subset_iff.mp hins).1
        have hP0 : P₀ ⊆ P := (Finset.insert_subset_iff.mp hins).2
        refine ⟨⟨hPg, hP0⟩, ?_⟩
        have hPm := (Finset.mem_filter.mp hPg).2.1
        have hfix_e : ∀ e ∈ P, e.image sw = e := by
          intro e heP
          by_cases hexy : e = {x, y}
          · subst hexy
            ext z
            simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton, sw]
            constructor
            · rintro ⟨w, hw | hw, rfl⟩
              · right; rw [hw]; exact Equiv.swap_apply_left x y
              · left; rw [hw]; exact Equiv.swap_apply_right x y
            · rintro (hz | hz)
              · exact ⟨y, Or.inr rfl, by rw [hz]; exact Equiv.swap_apply_right x y⟩
              · exact ⟨x, Or.inl rfl, by rw [hz]; exact Equiv.swap_apply_left x y⟩
          · have hdisj := hPm.2.1 e heP {x, y} hxyP hexy
            ext z
            simp only [Finset.mem_image, sw]
            constructor
            · rintro ⟨w, hwe, rfl⟩
              have hwx : w ≠ x := fun h => Finset.disjoint_left.mp hdisj hwe (by simp [h])
              have hwy : w ≠ y := fun h => Finset.disjoint_left.mp hdisj hwe (by simp [h])
              rwa [Equiv.swap_apply_of_ne_of_ne hwx hwy]
            · intro hze
              have hzx : z ≠ x := fun h => Finset.disjoint_left.mp hdisj hze (by simp [h])
              have hzy : z ≠ y := fun h => Finset.disjoint_left.mp hdisj hze (by simp [h])
              exact ⟨z, hze, Equiv.swap_apply_of_ne_of_ne hzx hzy⟩
        ext e
        simp only [ι, Finset.mem_image]
        constructor
        · rintro ⟨e', he', rfl⟩; rwa [hfix_e e' he']
        · intro he; exact ⟨e, he, hfix_e e he⟩
    rw [hfilt, ← Finset.sum_attach _ val]
    refine Finset.sum_congr rfl fun P _ => ?_
    have hP : IsMatching P.1 := (Finset.mem_filter.mp (Finset.mem_filter.mp P.2).1).2.1
    simp only [val, dif_pos hP]
  rw [hlhs, hrhs]
  -- Helper: `sw` fixes every edge in `P₀`, and preserves `omega` between all pairs of edges in any `P ∈ S`!
  have hfix_P0 : ∀ e ∈ P₀, e.image sw = e := by
    intro e he
    ext z
    simp only [Finset.mem_image, sw]
    constructor
    · rintro ⟨w, hwe, rfl⟩
      have hwx : w ≠ x := fun h => hx0 (Finset.mem_biUnion.mpr ⟨e, he, h ▸ hwe⟩)
      have hwy : w ≠ y := fun h => hy0 (Finset.mem_biUnion.mpr ⟨e, he, h ▸ hwe⟩)
      rwa [Equiv.swap_apply_of_ne_of_ne hwx hwy]
    · intro hze
      have hzx : z ≠ x := fun h => hx0 (Finset.mem_biUnion.mpr ⟨e, he, h ▸ hze⟩)
      have hzy : z ≠ y := fun h => hy0 (Finset.mem_biUnion.mpr ⟨e, he, h ▸ hze⟩)
      exact ⟨z, hze, Equiv.swap_apply_of_ne_of_ne hzx hzy⟩
  have hω_sw_pt : ∀ (a b : Fin (2 * 2 ^ h)),
      a ∉ P₀.biUnion id → b ∉ P₀.biUnion id →
      omega (f (sw a)) (f (sw b)) = omega (f a) (f b) := by
    intro a b ha hb
    by_cases hax : a = x
    · rw [hax, Equiv.swap_apply_left]
      by_cases hbx : b = x
      · rw [hbx, Equiv.swap_apply_left, omega_self, omega_self]
      · by_cases hby : b = y
        · rw [hby, Equiv.swap_apply_right, omega_comm]
        · rw [Equiv.swap_apply_of_ne_of_ne hbx hby, hωrest b hb hbx hby]
    · by_cases hay : a = y
      · rw [hay, Equiv.swap_apply_right]
        by_cases hbx : b = x
        · rw [hbx, Equiv.swap_apply_left, omega_comm]
        · by_cases hby : b = y
          · rw [hby, Equiv.swap_apply_right, omega_self, omega_self]
          · rw [Equiv.swap_apply_of_ne_of_ne hbx hby, (hωrest b hb hbx hby).symm]
      · rw [Equiv.swap_apply_of_ne_of_ne hax hay]
        by_cases hbx : b = x
        · rw [hbx, Equiv.swap_apply_left, omega_comm, omega_comm (f a), hωrest a ha hax hay]
        · by_cases hby : b = y
          · rw [hby, Equiv.swap_apply_right, omega_comm, omega_comm (f a), (hωrest a ha hax hay).symm]
          · rw [Equiv.swap_apply_of_ne_of_ne hbx hby]
  have hω_sw_P0 : ∀ (a : Fin (2 * 2 ^ h)) (e : Finset (Fin (2 * 2 ^ h))),
      e ∈ P₀ → omega (f (sw a)) (pairVec f e) = omega (f a) (pairVec f e) := by
    intro a e he
    by_cases hax : a = x
    · subst hax; rw [Equiv.swap_apply_left, hωP0 e he]
    · by_cases hay : a = y
      · subst hay; rw [Equiv.swap_apply_right, (hωP0 e he).symm]
      · rw [Equiv.swap_apply_of_ne_of_ne hax hay]
  refine sum_mod_two_eq_sum_fixed_points S ι val ?_ ?_ ?_
  · intro P hP
    simp only [S, GoodMatchings, Finset.mem_filter, Finset.mem_univ, true_and] at hP ⊢
    rcases hP with ⟨⟨hPm, hPc⟩, hP0⟩
    refine ⟨⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
    · intro e he
      rcases Finset.mem_image.mp he with ⟨e₀, he₀, rfl⟩
      rw [Finset.card_image_of_injective _ sw.injective, hPm.1 e₀ he₀]
    · intro e₁ h₁ e₂ h₂ hne
      rcases Finset.mem_image.mp h₁ with ⟨a₁, ha₁, rfl⟩
      rcases Finset.mem_image.mp h₂ with ⟨a₂, ha₂, rfl⟩
      have hane : a₁ ≠ a₂ := fun h => hne (congr_arg (Finset.image sw) h)
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      rcases Finset.mem_image.mp hz1 with ⟨w₁, hw₁, rfl⟩
      rcases Finset.mem_image.mp hz2 with ⟨w₂, hw₂, heq⟩
      exact Finset.disjoint_left.mp (hPm.2.1 a₁ ha₁ a₂ ha₂ hane) hw₁ (sw.injective heq.symm ▸ hw₂)
    · ext z
      simp only [Finset.mem_biUnion, id_eq, ι, Finset.mem_image, Finset.mem_univ, iff_true]
      have hz : sw z ∈ P.biUnion id := by rw [hPm.2.2]; exact Finset.mem_univ _
      rcases Finset.mem_biUnion.mp hz with ⟨e₀, he₀, hmem⟩
      exact ⟨e₀.image sw, ⟨e₀, he₀, rfl⟩, Finset.mem_image.mpr ⟨sw z, hmem, by simp [sw]⟩⟩
    · intro e he a ha b hb
      rcases Finset.mem_image.mp he with ⟨e₀, he₀, rfl⟩
      by_cases he0 : e₀ ∈ P₀
      · rw [hfix_P0 e₀ he0] at ha hb
        exact hPc e₀ he₀ a ha b hb
      · rcases Finset.mem_image.mp ha with ⟨a₀, ha₀, rfl⟩
        rcases Finset.mem_image.mp hb with ⟨b₀, hb₀, rfl⟩
        have ha_not : a₀ ∉ P₀.biUnion id := by
          intro hmem
          rcases Finset.mem_biUnion.mp hmem with ⟨e', he', ha'⟩
          have hne' : e₀ ≠ e' := fun h => he0 (h ▸ he')
          exact Finset.disjoint_left.mp (hPm.2.1 e₀ he₀ e' (hP0 he') hne') ha₀ ha'
        have hb_not : b₀ ∉ P₀.biUnion id := by
          intro hmem
          rcases Finset.mem_biUnion.mp hmem with ⟨e', he', hb'⟩
          have hne' : e₀ ≠ e' := fun h => he0 (h ▸ he')
          exact Finset.disjoint_left.mp (hPm.2.1 e₀ he₀ e' (hP0 he') hne') hb₀ hb'
        rw [hω_sw_pt a₀ b₀ ha_not hb_not]
        exact hPc e₀ he₀ a₀ ha₀ b₀ hb₀
    · intro e he
      exact Finset.mem_image.mpr ⟨e, hP0 he, hfix_P0 e he⟩
  · intro P _
    ext e
    simp only [ι, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨e₀, he₀, rfl⟩, rfl⟩
      have : (e₀.image sw).image sw = e₀ := by
        ext z; simp [Finset.mem_image, sw]
      rwa [this]
    · intro he
      refine ⟨e.image sw, ⟨e, he, rfl⟩, ?_⟩
      ext z; simp [Finset.mem_image, sw]
  · intro P hP
    have hP' : ι P ∈ S := by
      -- Already proved above; reuse cleanly:
      have hPm := (Finset.mem_filter.mp (Finset.mem_filter.mp hP).1).2.1
      have hPc := (Finset.mem_filter.mp (Finset.mem_filter.mp hP).1).2.2
      have hP0 := (Finset.mem_filter.mp hP).2
      simp only [S, GoodMatchings, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
      · intro e he; rcases Finset.mem_image.mp he with ⟨e₀, he₀, rfl⟩
        rw [Finset.card_image_of_injective _ sw.injective, hPm.1 e₀ he₀]
      · intro e₁ h₁ e₂ h₂ hne
        rcases Finset.mem_image.mp h₁ with ⟨a₁, ha₁, rfl⟩
        rcases Finset.mem_image.mp h₂ with ⟨a₂, ha₂, rfl⟩
        rw [Finset.disjoint_left]
        intro z hz1 hz2
        rcases Finset.mem_image.mp hz1 with ⟨w₁, hw₁, rfl⟩
        rcases Finset.mem_image.mp hz2 with ⟨w₂, hw₂, heq⟩
        exact Finset.disjoint_left.mp (hPm.2.1 a₁ ha₁ a₂ ha₂ (fun h => hne (congr_arg _ h)))
          hw₁ (sw.injective heq.symm ▸ hw₂)
      · ext z
        simp only [Finset.mem_biUnion, id_eq, ι, Finset.mem_image, Finset.mem_univ, iff_true]
        have hz : sw z ∈ P.biUnion id := by rw [hPm.2.2]; exact Finset.mem_univ _
        rcases Finset.mem_biUnion.mp hz with ⟨e₀, he₀, hmem⟩
        exact ⟨e₀.image sw, ⟨e₀, he₀, rfl⟩, Finset.mem_image.mpr ⟨sw z, hmem, by simp [sw]⟩⟩
      · intro e he a ha b hb
        rcases Finset.mem_image.mp he with ⟨e₀, he₀, rfl⟩
        by_cases he0 : e₀ ∈ P₀
        · rw [hfix_P0 e₀ he0] at ha hb; exact hPc e₀ he₀ a ha b hb
        · rcases Finset.mem_image.mp ha with ⟨a₀, ha₀, rfl⟩
          rcases Finset.mem_image.mp hb with ⟨b₀, hb₀, rfl⟩
          have ha_not : a₀ ∉ P₀.biUnion id := by
            intro hm; rcases Finset.mem_biUnion.mp hm with ⟨e', he', ha'⟩
            exact Finset.disjoint_left.mp (hPm.2.1 e₀ he₀ e' (hP0 he') (fun h => he0 (h ▸ he'))) ha₀ ha'
          have hb_not : b₀ ∉ P₀.biUnion id := by
            intro hm; rcases Finset.mem_biUnion.mp hm with ⟨e', he', hb'⟩
            exact Finset.disjoint_left.mp (hPm.2.1 e₀ he₀ e' (hP0 he') (fun h => he0 (h ▸ he'))) hb₀ hb'
          rw [hω_sw_pt a₀ b₀ ha_not hb_not]; exact hPc e₀ he₀ a₀ ha₀ b₀ hb₀
      · intro e he; exact Finset.mem_image.mpr ⟨e, hP0 he, hfix_P0 e he⟩
    have hPm : IsMatching P := (Finset.mem_filter.mp (Finset.mem_filter.mp hP).1).2.1
    have hPm' : IsMatching (ι P) := (Finset.mem_filter.mp (Finset.mem_filter.mp hP').1).2.1
    have hP0 := (Finset.mem_filter.mp hP).2
    simp only [val, dif_pos hPm, dif_pos hPm']
    let eP := matchingEquiv hPm
    let eQ := matchingEquiv hPm'
    let emb : {e // e ∈ P} ≃ {e // e ∈ ι P} :=
      { toFun := fun e => ⟨e.1.image sw, Finset.mem_image_of_mem _ e.2⟩
        invFun := fun e => ⟨e.1.image sw, by
          rcases Finset.mem_image.mp e.2 with ⟨e₀, he₀, heq⟩
          have : e.1.image sw = e₀ := by rw [← heq]; ext z; simp [Finset.mem_image, sw]
          rwa [this]⟩
        left_inv := fun e => by ext z; simp [Finset.mem_image, sw]
        right_inv := fun e => by ext z; simp [Finset.mem_image, sw] }
    let σ : Equiv.Perm (Fin (2 ^ h)) := eP.trans (emb.trans eQ.symm)
    refine goodTreeCount_congr_equiv h _ _ σ fun r₁ r₂ => ?_
    have h1 : (eQ (σ r₁)).1 = (eP r₁).1.image sw := by simp [σ, emb]
    have h2 : (eQ (σ r₂)).1 = (eP r₂).1.image sw := by simp [σ, emb]
    rw [h1, h2]
    let e₁ := (eP r₁).1
    let e₂ := (eP r₂).1
    have he1P : e₁ ∈ P := (eP r₁).2
    have he2P : e₂ ∈ P := (eP r₂).2
    by_cases h10 : e₁ ∈ P₀
    · rw [hfix_P0 e₁ h10]
      by_cases h20 : e₂ ∈ P₀
      · rw [hfix_P0 e₂ h20]
      · simp only [pairVec, Finset.sum_image (fun a _ b _ hab => sw.injective hab),
          omega_sum_right]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [omega_comm, omega_comm _ (f b)]
        exact hω_sw_P0 b e₁ h10
    · by_cases h20 : e₂ ∈ P₀
      · rw [hfix_P0 e₂ h20]
        simp only [pairVec, Finset.sum_image (fun a _ b _ hab => sw.injective hab),
          omega_sum_left]
        refine Finset.sum_congr rfl fun a _ => hω_sw_P0 a e₂ h20
      · simp only [pairVec, Finset.sum_image (fun a _ b _ hab => sw.injective hab),
          omega_sum_left, omega_sum_right]
        refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
        have ha_not : a ∉ P₀.biUnion id := by
          intro hm; rcases Finset.mem_biUnion.mp hm with ⟨e', he', ha'⟩
          exact Finset.disjoint_left.mp (hPm.2.1 e₂ he2P e' (hP0 he') (fun h => h20 (h ▸ he'))) ha ha'
        have hb_not : b ∉ P₀.biUnion id := by
          intro hm; rcases Finset.mem_biUnion.mp hm with ⟨e', he', hb'⟩
          exact Finset.disjoint_left.mp (hPm.2.1 e₁ he1P e' (hP0 he') (fun h => h10 (h ▸ he'))) hb hb'
        exact hω_sw_pt b a hb_not ha_not

/-- If `omega (f x) (f y) = 0` for all `x, y`, then `goodTreeCount h f` is odd. -/
theorem goodTreeCount_zero_omega_odd {s : ℕ} :
    ∀ (h : ℕ) (f : Fin (2 ^ h) → Symp s),
      (∀ x y, omega (f x) (f y) = 0) → goodTreeCount h f % 2 = 1
  | 0, _, _ => rfl
  | h + 1, f, hω => by
      let f' : Fin (2 * 2 ^ h) → Symp s := fun i => f ⟨i.1, by rw [pow_succ']; exact i.2⟩
      have hω' : ∀ x y : Fin (2 * 2 ^ h), omega (f' x) (f' y) = 0 := fun x y => hω _ _
      -- Build the explicit matching `P_full = { {2r, 2r+1} | r : Fin (2^h) }` one pair at a time!
      let pairR (r : Fin (2 ^ h)) : Finset (Fin (2 * 2 ^ h)) :=
        {⟨2 * r.1, by omega⟩, ⟨2 * r.1 + 1, by omega⟩}
      let partialP (k : ℕ) : Finset (Finset (Fin (2 * 2 ^ h))) :=
        (Finset.univ.filter fun r : Fin (2 ^ h) => r.1 < k).image pairR
      have hstep : ∀ k ≤ 2 ^ h,
          (∑ P ∈ ((GoodMatchings f').filter (fun P => partialP k ⊆ P)).attach,
            goodTreeCount h (fun r => pairVec f'
              (matchingEquiv (Finset.mem_filter.mp (Finset.mem_filter.mp P.2).1).2.1 r).1)) % 2 =
          goodTreeCount (h + 1) f % 2 := by
        intro k hk
        induction k with
        | zero =>
            have h0 : partialP 0 = ∅ := by simp [partialP]
            have hfilt : (GoodMatchings f').filter (fun P => partialP 0 ⊆ P) = GoodMatchings f' := by
              simp [h0]
            simp only [goodTreeCount]
            have hsum_eq :
                ∑ P ∈ ((GoodMatchings f').filter (fun P => partialP 0 ⊆ P)).attach,
                  goodTreeCount h (fun r => pairVec f'
                    (matchingEquiv (Finset.mem_filter.mp (Finset.mem_filter.mp P.2).1).2.1 r).1) =
                ∑ P ∈ (GoodMatchings f').attach,
                  goodTreeCount h (fun r => pairVec f'
                    (matchingEquiv (Finset.mem_filter.mp P.2).2.1 r).1) := by
              refine Finset.sum_bij (fun P _ => ⟨P.1, (Finset.mem_filter.mp P.2).1⟩)
                (fun _ _ => Finset.mem_attach _ _)
                (fun _ _ _ _ h => Subtype.ext (Subtype.mk.inj h))
                (fun Q _ => ⟨⟨Q.1, by rw [hfilt]; exact Q.2⟩, Finset.mem_attach _ _, rfl⟩)
                (fun P _ => rfl)
            rw [hsum_eq]
        | succ k ih =>
            have hk_lt : k < 2 ^ h := by omega
            let rk : Fin (2 ^ h) := ⟨k, hk_lt⟩
            let x : Fin (2 * 2 ^ h) := ⟨2 * k, by omega⟩
            let y : Fin (2 * 2 ^ h) := ⟨2 * k + 1, by omega⟩
            have hxy : x ≠ y := by intro heq; have := congr_arg Fin.val heq; simp [x, y] at this
            have hins : partialP (k + 1) = insert {x, y} (partialP k) := by
              ext e
              simp only [partialP, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_insert]
              constructor
              · rintro ⟨r, hr, rfl⟩
                by_cases hrk : r.1 = k
                · left; ext z; simp [pairR, x, y, hrk]
                · right; exact ⟨r, by omega, rfl⟩
              · rintro (rfl | ⟨r, hr, rfl⟩)
                · exact ⟨rk, by simp [rk], rfl⟩
                · exact ⟨r, by omega, rfl⟩
            have hx0 : x ∉ (partialP k).biUnion id := by
              simp only [partialP, Finset.mem_biUnion, id_eq, Finset.mem_image, Finset.mem_filter,
                Finset.mem_univ, true_and]
              rintro ⟨_, ⟨r, hr, rfl⟩, hx'⟩
              simp only [pairR, Finset.mem_insert, Finset.mem_singleton] at hx'
              rcases hx' with hx' | hx' <;> (have := congr_arg Fin.val hx'; simp [x] at this; omega)
            have hy0 : y ∉ (partialP k).biUnion id := by
              simp only [partialP, Finset.mem_biUnion, id_eq, Finset.mem_image, Finset.mem_filter,
                Finset.mem_univ, true_and]
              rintro ⟨_, ⟨r, hr, rfl⟩, hy'⟩
              simp only [pairR, Finset.mem_insert, Finset.mem_singleton] at hy'
              rcases hy' with hy' | hy' <;> (have := congr_arg Fin.val hy'; simp [y] at this; omega)
            rw [← ih (by omega), hins]
            symm
            exact twin_swap_mod_two f' (partialP k) x y hxy hx0 hy0 (hω' x y)
              (fun e _ => by simp [pairVec, omega_sum_right, hω'])
              (fun z _ _ _ => by simp [hω'])
      have hfull_m : IsMatching (partialP (2 ^ h)) := by
        refine ⟨?_, ?_, ?_⟩
        · intro e he
          simp only [partialP, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at he
          rcases he with ⟨r, _, rfl⟩
          exact Finset.card_pair (by intro h; have := congr_arg Fin.val h; dsimp at this; omega)
        · intro e₁ h₁ e₂ h₂ hne
          simp only [partialP, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
          rcases h₁ with ⟨r₁, _, rfl⟩
          rcases h₂ with ⟨r₂, _, rfl⟩
          have hrne : r₁ ≠ r₂ := fun h => hne (congr_arg pairR h)
          rw [Finset.disjoint_left]
          intro z hz1 hz2
          simp only [pairR, Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
          rcases hz1 with rfl | rfl <;> rcases hz2 with h' | h' <;>
            (have := congr_arg Fin.val h'; dsimp at this; exact hrne (Fin.ext (by omega)))
        · ext z
          simp only [partialP, Finset.mem_biUnion, id_eq, Finset.mem_image, Finset.mem_filter,
            Finset.mem_univ, true_and, iff_true]
          refine ⟨pairR ⟨z.1 / 2, by omega⟩, ⟨⟨z.1 / 2, by omega⟩, by omega, rfl⟩, ?_⟩
          simp only [pairR, Finset.mem_insert, Finset.mem_singleton]
          by_cases hm : z.1 % 2 = 0
          · left; ext; dsimp; omega
          · right; ext; dsimp; omega
      have hfull_good : partialP (2 ^ h) ∈ GoodMatchings f' :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfull_m, fun e _ a _ b _ => hω' a b⟩
      have hsing : (GoodMatchings f').filter (fun P => partialP (2 ^ h) ⊆ P) = {partialP (2 ^ h)} := by
        ext P
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hPg, hsub⟩
          have hPm := (Finset.mem_filter.mp hPg).2.1
          exact (Finset.eq_of_subset_of_card_le hsub
            (by rw [card_of_isMatching hPm, card_of_isMatching hfull_m])).symm
        · rintro rfl; exact ⟨hfull_good, le_refl _⟩
      rw [← hstep (2 ^ h) (le_refl _)]
      have hsum_sing :
          ∑ P ∈ ((GoodMatchings f').filter (fun P => partialP (2 ^ h) ⊆ P)).attach,
            goodTreeCount h (fun r => pairVec f'
              (matchingEquiv (Finset.mem_filter.mp (Finset.mem_filter.mp P.2).1).2.1 r).1) =
          goodTreeCount h (fun r => pairVec f' (matchingEquiv hfull_m r).1) := by
        have hmem_sing : partialP (2 ^ h) ∈ (GoodMatchings f').filter (fun P => partialP (2 ^ h) ⊆ P) := by
          rw [hsing]; exact Finset.mem_singleton_self _
        rw [Finset.sum_eq_single ⟨partialP (2 ^ h), hmem_sing⟩]
        · intro P _ hne
          exfalso; apply hne
          exact Subtype.ext (Finset.mem_singleton.mp (hsing ▸ P.2))
        · intro h; exact (h (Finset.mem_attach _ _)).elim
      rw [hsum_sing]
      exact goodTreeCount_zero_omega_odd h _ (fun r₁ r₂ => by
        simp [pairVec, omega_sum_left, omega_sum_right, hω'])

set_option maxHeartbeats 1200000 in
/-- Even-flag parity theorem: if `v : Fin (2^(s-1)) → Vec2 s` has even top-bit strata,
and `w i = (e_{s-1} + e_{k_i}, e_{s-1} + v_i)`, then `goodTreeCount (s - 1) w % 2 = 1`. -/
theorem goodTreeCount_even_flag_odd {s : ℕ} (hs : 2 ≤ s)
    (v : Fin (2 ^ (s - 1)) → Vec2 s)
    (hv_nz : ∀ i, v i ≠ 0)
    (hflag : ∀ k : Fin s, Even (Finset.univ.filter (fun i => IsTopBit (v i) k)).card) :
    let topBit : Fin (2 ^ (s - 1)) → Fin s := fun i => Classical.choose (exists_unique_isTopBit (hv_nz i))
    let d0 : Vec2 s := stdBasis ⟨s - 1, by omega⟩
    let w : Fin (2 ^ (s - 1)) → Symp s := fun i => (d0 + stdBasis (topBit i), d0 + v i)
    goodTreeCount (s - 1) w % 2 = 1 := by
  intro topBit d0 w
  have htop : ∀ i, IsTopBit (v i) (topBit i) := fun i =>
    (Classical.choose_spec (exists_unique_isTopBit (hv_nz i))).1
  have htop_eq : ∀ i k, IsTopBit (v i) k ↔ topBit i = k := fun i k =>
    ⟨fun hk => ((Classical.choose_spec (exists_unique_isTopBit (hv_nz i))).2 k hk).symm,
     fun h => h ▸ htop i⟩
  -- Key symplectic cancellation: `(d0, d0) = (e_{s-1}, e_{s-1})` drops out of `omega (w i) (w j)`!
  have hω_w : ∀ i j : Fin (2 ^ (s - 1)),
      omega (w i) (w j) = v j (topBit i) + v i (topBit j) := by
    intro i j
    have hd0_cancel : ∀ x : Fin (2 ^ (s - 1)), dot2 d0 (v x) + d0 (topBit x) = 0 := by
      intro x
      rw [dot2_stdBasis_left]
      by_cases hlast : topBit x = ⟨s - 1, by omega⟩
      · have hv1 : v x ⟨s - 1, by omega⟩ = 1 := hlast ▸ (htop x).1
        simp [d0, stdBasis, hlast, hv1, zmod2_add_self]
      · have hlt : topBit x < ⟨s - 1, by omega⟩ :=
          lt_of_le_of_ne (by show (topBit x).1 ≤ s - 1; omega) hlast
        have hv0 : v x ⟨s - 1, by omega⟩ = 0 := (htop x).2 ⟨s - 1, by omega⟩ hlt
        simp [d0, stdBasis, hv0, hlast]
    simp only [w, omega, dot2_add_left, dot2_add_right, dot2_stdBasis_left]
    have h1 := hd0_cancel i
    have h2 := hd0_cancel j
    have hd00 : dot2 d0 d0 + dot2 d0 d0 = 0 := zmod2_add_self _
    calc dot2 d0 d0 + d0 (topBit i) + (dot2 d0 (v j) + v j (topBit i)) +
          (dot2 d0 d0 + d0 (topBit j) + (dot2 d0 (v i) + v i (topBit j)))
        = (dot2 d0 d0 + dot2 d0 d0) +
          (dot2 d0 (v i) + d0 (topBit i)) +
          (dot2 d0 (v j) + d0 (topBit j)) +
          (v j (topBit i) + v i (topBit j)) := by ring
      _ = v j (topBit i) + v i (topBit j) := by rw [hd00, h1, h2]; ring
  -- Write `s - 1 = h + 1` where `h = s - 2`.
  obtain ⟨h, hh⟩ : ∃ h, s - 1 = h + 1 := ⟨s - 2, by omega⟩
  have hcast : ∀ (n m : ℕ) (hnm : n = m) (g : Fin (2 ^ n) → Symp s),
      goodTreeCount n g = goodTreeCount m (fun i => g ⟨i.1, by rw [hnm]; exact i.2⟩) := by
    intro n m hnm g; subst hnm; rfl
  rw [hcast (s - 1) (h + 1) hh w]
  let eC : Fin (2 * 2 ^ h) ≃ Fin (2 ^ (s - 1)) := finCongr (by rw [hh, pow_succ'])
  let w' : Fin (2 * 2 ^ h) → Symp s := fun i => w (eC i)
  let tb : Fin (2 * 2 ^ h) → Fin s := fun i => topBit (eC i)
  -- For any `x, y` with `tb x = tb y = k`:
  -- 1. `omega (w' x) (w' y) = 0`
  -- 2. For any `z` with `k ≤ tb z`, `omega (w' x) (w' z) = omega (w' y) (w' z)`!
  have hω_same : ∀ x y : Fin (2 * 2 ^ h), tb x = tb y → omega (w' x) (w' y) = 0 := by
    intro x y hxy
    simp only [w', hω_w]
    have h1 : v (eC y) (topBit (eC x)) = 1 := by rw [show topBit (eC x) = topBit (eC y) from hxy]; exact (htop _).1
    have h2 : v (eC x) (topBit (eC y)) = 1 := by rw [← show topBit (eC x) = topBit (eC y) from hxy]; exact (htop _).1
    rw [h1, h2, zmod2_add_self]
  have hω_twin : ∀ x y z : Fin (2 * 2 ^ h), tb x = tb y → tb x ≤ tb z →
      omega (w' x) (w' z) = omega (w' y) (w' z) := by
    intro x y z hxy hxz
    by_cases heq : tb x = tb z
    · rw [hω_same x z heq, hω_same y z (hxy.symm.trans heq)]
    · have hlt : tb x < tb z := lt_of_le_of_ne hxz heq
      have hlt' : tb y < tb z := hxy ▸ hlt
      simp only [w', hω_w]
      have hx0 : v (eC x) (topBit (eC z)) = 0 := (htop (eC x)).2 _ hlt
      have hy0 : v (eC y) (topBit (eC z)) = 0 := (htop (eC y)).2 _ hlt'
      rw [hx0, hy0, show topBit (eC x) = topBit (eC y) from hxy]
  -- Partition each stratum `I_k` (which has even size) into disjoint pairs!
  have hstratum_even : ∀ k : Fin s, Even (Finset.univ.filter fun i : Fin (2 * 2 ^ h) => tb i = k).card := by
    intro k
    have hcard : (Finset.univ.filter fun i : Fin (2 * 2 ^ h) => tb i = k).card =
        (Finset.univ.filter fun i : Fin (2 ^ (s - 1)) => IsTopBit (v i) k).card := by
      refine Finset.card_bij (fun i _ => eC i) ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact (htop_eq _ _).mpr hi
      · intro _ _ _ _ heq; exact eC.injective heq
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        refine ⟨eC.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, eC.apply_symm_apply j⟩
        simp only [tb, eC.apply_symm_apply]
        exact (htop_eq _ _).mp hj
    rw [hcard]
    exact hflag k
  -- Helper: any even-sized `Finset` can be partitioned into disjoint 2-element sets!
  have hex_pair_list : ∀ (U : Finset (Fin (2 * 2 ^ h))), Even U.card →
      ∃ L : List (Fin (2 * 2 ^ h) × Fin (2 * 2 ^ h)),
        (∀ p ∈ L, p.1 ≠ p.2) ∧
        (L.map fun p => ({p.1, p.2} : Finset _)).Nodup ∧
        (∀ p ∈ L, p.1 ∈ U ∧ p.2 ∈ U) ∧
        (∀ p₁ ∈ L, ∀ p₂ ∈ L, p₁ ≠ p₂ → Disjoint ({p₁.1, p₁.2} : Finset _) {p₂.1, p₂.2}) ∧
        (L.map fun p => ({p.1, p.2} : Finset _)).toFinset.biUnion id = U := by
    intro U
    induction hcard : U.card using Nat.strong_induction_on generalizing U with
    | h n ih =>
        intro heven
        by_cases hU : U = ∅
        · subst hU; exact ⟨[], by simp, by simp, by simp, by simp, by simp⟩
        · rcases Finset.nonempty_iff_ne_empty.mpr hU with ⟨a, ha⟩
          have hcard_ge2 : 2 ≤ U.card := by
            rcases heven with ⟨k, hk⟩
            have hpos : 0 < U.card := Finset.card_pos.mpr ⟨a, ha⟩
            omega
          have hne_erase : (U.erase a).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem ha]; omega)
          rcases hne_erase with ⟨b, hb⟩
          have hab : a ≠ b := (Finset.mem_erase.mp hb).1.symm
          have hbU : b ∈ U := Finset.mem_of_mem_erase hb
          let U' := (U.erase a).erase b
          have hU'card : U'.card = n - 2 := by
            dsimp only [U']
            rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem ha, hcard]
            omega
          have hU'even : Even U'.card := by
            rcases heven with ⟨k, hk⟩
            exact ⟨k - 1, by omega⟩
          rcases ih U'.card (by omega) U' rfl hU'even with ⟨L', hne', hnd', hmem', hdisj', hbi'⟩
          refine ⟨(a, b) :: L', ?_, ?_, ?_, ?_, ?_⟩
          · intro p hp; rcases List.mem_cons.mp hp with rfl | hp'; exact hab; exact hne' p hp'
          · rw [List.map_cons, List.nodup_cons]
            refine ⟨?_, hnd'⟩
            intro hmem
            rcases List.mem_map.mp hmem with ⟨p, hpL, hpeq⟩
            have ha_in : a ∈ ({p.1, p.2} : Finset _) := by rw [hpeq]; simp
            have haU' : a ∈ U' := by
              simp only [Finset.mem_insert, Finset.mem_singleton] at ha_in
              rcases ha_in with rfl | rfl
              · exact (hmem' p hpL).1
              · exact (hmem' p hpL).2
            exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase haU')).1 rfl
          · intro p hp
            rcases List.mem_cons.mp hp with rfl | hp'
            · exact ⟨ha, hbU⟩
            · exact ⟨Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hmem' p hp').1),
                     Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hmem' p hp').2)⟩
          · intro p₁ h₁ p₂ h₂ hne12
            rcases List.mem_cons.mp h₁ with rfl | h₁' <;> rcases List.mem_cons.mp h₂ with rfl | h₂'
            · exact (hne12 rfl).elim
            · rw [Finset.disjoint_left]
              intro z hz1 hz2
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
              have hzU' : z ∈ U' := by rcases hz2 with rfl | rfl; exact (hmem' p₂ h₂').1; exact (hmem' p₂ h₂').2
              rcases hz1 with rfl | rfl
              · exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase hzU')).1 rfl
              · exact (Finset.mem_erase.mp hzU').1 rfl
            · rw [Finset.disjoint_right]
              intro z hz2 hz1
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
              have hzU' : z ∈ U' := by rcases hz1 with rfl | rfl; exact (hmem' p₁ h₁').1; exact (hmem' p₁ h₁').2
              rcases hz2 with rfl | rfl
              · exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase hzU')).1 rfl
              · exact (Finset.mem_erase.mp hzU').1 rfl
            · exact hdisj' p₁ h₁' p₂ h₂' hne12
          · rw [List.map_cons, List.toFinset_cons, Finset.biUnion_insert, id_eq, hbi']
            ext z
            simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, U', Finset.mem_erase]
            by_cases hza : z = a
            · subst hza; simp [ha]
            · by_cases hzb : z = b
              · subst hzb; simp [hbU]
              · simp [hza, hzb]
  -- Choose an ordered list of pairs `L_k` for each stratum `k`, then concatenate in order `k = 0, ..., s - 1`!
  have hstrat_L : ∀ k : Fin s,
      ∃ L : List (Fin (2 * 2 ^ h) × Fin (2 * 2 ^ h)),
        L.Nodup ∧
        (∀ p ∈ L, p.1 ≠ p.2 ∧ tb p.1 = k ∧ tb p.2 = k) ∧
        (∀ p₁ ∈ L, ∀ p₂ ∈ L, p₁ ≠ p₂ → Disjoint ({p₁.1, p₁.2} : Finset _) {p₂.1, p₂.2}) ∧
        (L.map fun p => ({p.1, p.2} : Finset _)).toFinset.biUnion id =
          Finset.univ.filter (fun i => tb i = k) := by
    intro k
    rcases hex_pair_list (Finset.univ.filter fun i => tb i = k) (hstratum_even k) with
      ⟨L, hne, hnd, hmem, hdisj, hbi⟩
    exact ⟨L, List.Nodup.of_map _ hnd, fun p hp => ⟨hne p hp, (Finset.mem_filter.mp (hmem p hp).1).2,
      (Finset.mem_filter.mp (hmem p hp).2).2⟩, hdisj, hbi⟩
  choose Lk hLk_nd hLk_spec hLk_disj hLk_bi using hstrat_L
  -- Concatenate `Lk 0 ++ Lk 1 ++ ... ++ Lk (s - 1)` into a single list `Lall` of pairs ordered by non-decreasing `tb`!
  let Lall : List (Fin (2 * 2 ^ h) × Fin (2 * 2 ^ h)) := ((List.finRange s).map Lk).flatten
  -- Helper: fold `twin_swap_mod_two` along prefixes of `Lall`!
  have hLall_step : ∀ (prefixL suffixL : List (Fin (2 * 2 ^ h) × Fin (2 * 2 ^ h))),
      prefixL ++ suffixL = Lall →
      let P_pre : Finset (Finset (Fin (2 * 2 ^ h))) := (prefixL.map fun p => {p.1, p.2}).toFinset
      (∀ e ∈ P_pre, ∀ z : Fin (2 * 2 ^ h), z ∉ P_pre.biUnion id → omega (pairVec w' e) (w' z) = 0) →
      (∑ P ∈ ((GoodMatchings w').filter (fun P => P_pre ⊆ P)).attach,
        goodTreeCount h (fun r => pairVec w'
          (matchingEquiv (Finset.mem_filter.mp (Finset.mem_filter.mp P.2).1).2.1 r).1)) % 2 =
      (∑ P ∈ ((GoodMatchings w').filter (fun P => (Lall.map fun p => {p.1, p.2}).toFinset ⊆ P)).attach,
        goodTreeCount h (fun r => pairVec w'
          (matchingEquiv (Finset.mem_filter.mp (Finset.mem_filter.mp P.2).1).2.1 r).1)) % 2 := by
    intro prefixL suffixL
    induction suffixL generalizing prefixL with
    | nil =>
        intro hcat
        dsimp only
        intro _
        simp only [List.append_nil] at hcat
        subst hcat
        rfl
    | cons p rest ih =>
        intro hcat
        dsimp only
        intro hpre_zero
        let P_pre : Finset (Finset (Fin (2 * 2 ^ h))) := (prefixL.map fun q => {q.1, q.2}).toFinset
        have hp_mem : p ∈ Lall := by rw [← hcat]; simp
        rcases List.mem_flatten.mp hp_mem with ⟨L', hL', hpL'⟩
        rcases List.mem_map.mp hL' with ⟨k, _, rfl⟩
        have hp_spec := hLk_spec k p hpL'
        -- Every element `z ∉ P_pre.biUnion id` has `k ≤ tb z`!
        have hz_ge : ∀ z : Fin (2 * 2 ^ h), z ∉ P_pre.biUnion id → k ≤ tb z := by
          intro z hz
          by_contra hlt
          push Not at hlt
          -- Since `tb z < k`, `z` belongs to `Lk (tb z)`, which appears in `prefixL`!
          have hz_bi : z ∈ ((Lk (tb z)).map fun q => ({q.1, q.2} : Finset _)).toFinset.biUnion id := by
            rw [hLk_bi (tb z)]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
          rcases Finset.mem_biUnion.mp hz_bi with ⟨e, he, hze⟩
          rcases List.mem_toFinset.mp he |> List.mem_map.mp with ⟨q, hqL, rfl⟩
          -- Show `q ∈ prefixL` because `Lk (tb z)` precedes `Lk k` in `(List.finRange s).map Lk`,
          -- and `p ∈ Lk k` is the head of `suffixL`!
          have hq_pre : q ∈ prefixL := by
            have hq_all : q ∈ Lall := List.mem_flatten.mpr ⟨Lk (tb z), List.mem_map_of_mem (List.mem_finRange _), hqL⟩
            rw [← hcat, List.mem_append] at hq_all
            rcases hq_all with h1 | h2
            · exact h1
            · -- Impossible: `q ∈ Lk (tb z)` cannot appear in `p :: rest` since `Lall` is sorted by `tb ·.1`!
              exfalso
              have hsorted : (Lall.map fun r => tb r.1).Pairwise (· ≤ ·) := by
                have hfl : Lall.map (fun r => tb r.1) = ((List.finRange s).map fun j => (Lk j).map fun r => tb r.1).flatten := by
                  simp [Lall, List.map_flatten, List.map_map, Function.comp_def]
                rw [hfl, List.pairwise_flatten]
                refine ⟨?_, ?_⟩
                · intro l hl
                  rcases List.mem_map.mp hl with ⟨j, _, rfl⟩
                  rw [List.pairwise_map]
                  exact List.pairwise_iff_getElem.mpr fun a b ha hb _ => by
                    have h1 := (hLk_spec j _ (List.getElem_mem ha)).2.1
                    have h2 := (hLk_spec j _ (List.getElem_mem hb)).2.1
                    rw [h1, h2]
                · rw [List.pairwise_map]
                  refine (List.pairwise_lt_finRange s).imp_of_mem ?_
                  intro j₁ j₂ _ _ hlt' x hx y hy
                  rcases List.mem_map.mp hx with ⟨r₁, hr₁, rfl⟩
                  rcases List.mem_map.mp hy with ⟨r₂, hr₂, rfl⟩
                  rw [(hLk_spec j₁ r₁ hr₁).2.1, (hLk_spec j₂ r₂ hr₂).2.1]
                  exact le_of_lt hlt'
              rw [← hcat, List.map_append, List.map_cons, List.pairwise_append] at hsorted
              have hp_le := (List.pairwise_cons.mp hsorted.2.1).1
              rcases List.mem_cons.mp h2 with hqp | hrest
              · have h1 := (hLk_spec (tb z) q hqL).2.1
                rw [hqp, hp_spec.2.1] at h1
                exact lt_irrefl _ (h1 ▸ hlt)
              · have hle := hp_le (tb q.1) (List.mem_map_of_mem hrest)
                rw [hp_spec.2.1, (hLk_spec (tb z) q hqL).2.1] at hle
                exact not_lt_of_ge hle hlt
          exact hz (Finset.mem_biUnion.mpr ⟨{q.1, q.2}, List.mem_toFinset.mpr (List.mem_map_of_mem hq_pre), hze⟩)
        -- Also `p.1, p.2 ∉ P_pre.biUnion id` (by disjointness of pairs in `Lall`)!
        have hp_not_pre : p.1 ∉ P_pre.biUnion id ∧ p.2 ∉ P_pre.biUnion id := by
          have hdisj_all : ∀ q ∈ prefixL, Disjoint ({p.1, p.2} : Finset _) {q.1, q.2} := by
            intro q hq
            have hq_all : q ∈ Lall := by rw [← hcat]; exact List.mem_append_left _ hq
            rcases List.mem_flatten.mp hq_all with ⟨Lq, hLq, hqLq⟩
            rcases List.mem_map.mp hLq with ⟨kq, _, rfl⟩
            by_cases hkeq : k = kq
            · subst hkeq
              have hne_pq : p ≠ q := by
                intro heq; subst heq
                have hnd_all : Lall.Nodup := by
                  rw [List.nodup_flatten]
                  refine ⟨?_, ?_⟩
                  · intro l hl
                    rcases List.mem_map.mp hl with ⟨j, _, rfl⟩
                    exact hLk_nd j
                  · rw [List.pairwise_map]
                    refine (List.nodup_finRange s).imp_of_mem ?_
                    intro j₁ j₂ _ _ hne
                    rw [List.disjoint_left]
                    intro r hr₁ hr₂
                    exact hne ((hLk_spec j₁ r hr₁).2.1.symm.trans (hLk_spec j₂ r hr₂).2.1)
                rw [← hcat, List.nodup_append] at hnd_all
                exact hnd_all.2.2 p hq p List.mem_cons_self rfl
              exact hLk_disj k p hpL' q hqLq hne_pq
            · rw [Finset.disjoint_left]
              intro z hz1 hz2
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
              have h1 : tb z = k := by rcases hz1 with rfl | rfl; exact hp_spec.2.1; exact hp_spec.2.2
              have h2 : tb z = kq := by rcases hz2 with rfl | rfl; exact (hLk_spec kq q hqLq).2.1; exact (hLk_spec kq q hqLq).2.2
              exact hkeq (h1.symm.trans h2)
          constructor <;> (
            intro hm
            rcases Finset.mem_biUnion.mp hm with ⟨e, he, hz⟩
            rcases List.mem_toFinset.mp he |> List.mem_map.mp with ⟨q, hq, rfl⟩
            exact Finset.disjoint_left.mp (hdisj_all q hq) (by simp) hz)
        -- Apply `twin_swap_mod_two` for `p.1, p.2`!
        have hswap := twin_swap_mod_two w' P_pre p.1 p.2 hp_spec.1 hp_not_pre.1 hp_not_pre.2
          (hω_same p.1 p.2 (hp_spec.2.1.trans hp_spec.2.2.symm))
          (fun e he => by
            rw [omega_comm, hpre_zero e he p.1 hp_not_pre.1, omega_comm, hpre_zero e he p.2 hp_not_pre.2])
          (fun z hz _ _ => hω_twin p.1 p.2 z (hp_spec.2.1.trans hp_spec.2.2.symm)
            (hp_spec.2.1.symm ▸ hz_ge z hz))
        rw [hswap]
        have hins_eq : insert ({p.1, p.2} : Finset _) P_pre = ((prefixL ++ [p]).map fun q => {q.1, q.2}).toFinset := by
          ext e; simp [P_pre]
        rw [hins_eq]
        refine ih (prefixL ++ [p]) (by rw [List.append_assoc, List.singleton_append, hcat]) ?_
        intro e he z hz
        rw [← hins_eq] at he hz
        have hz_pre : z ∉ P_pre.biUnion id := fun h => hz (by
          rw [Finset.biUnion_insert]; exact Finset.mem_union_right _ h)
        rcases Finset.mem_insert.mp he with rfl | he_pre
        · rw [pairVec, Finset.sum_pair hp_spec.1, omega_add_left]
          have htw := hω_twin p.1 p.2 z (hp_spec.2.1.trans hp_spec.2.2.symm) (hp_spec.2.1.symm ▸ hz_ge z hz_pre)
          rw [htw, zmod2_add_self]
        · exact hpre_zero e he_pre z hz_pre
  -- Apply `hLall_step [] Lall`:
  let P_full : Finset (Finset (Fin (2 * 2 ^ h))) := (Lall.map fun p => {p.1, p.2}).toFinset
  have hfull_m : IsMatching P_full := by
    refine ⟨?_, ?_, ?_⟩
    · intro e he
      rcases List.mem_toFinset.mp he |> List.mem_map.mp with ⟨p, hp, rfl⟩
      rcases List.mem_flatten.mp hp with ⟨L', hL', hpL'⟩
      rcases List.mem_map.mp hL' with ⟨k, _, rfl⟩
      exact Finset.card_pair (hLk_spec k p hpL').1
    · intro e₁ h₁ e₂ h₂ hne
      rcases List.mem_toFinset.mp h₁ |> List.mem_map.mp with ⟨p₁, hp₁, rfl⟩
      rcases List.mem_toFinset.mp h₂ |> List.mem_map.mp with ⟨p₂, hp₂, rfl⟩
      rcases List.mem_flatten.mp hp₁ with ⟨L₁, hL₁, hpL₁⟩
      rcases List.mem_map.mp hL₁ with ⟨k₁, _, rfl⟩
      rcases List.mem_flatten.mp hp₂ with ⟨L₂, hL₂, hpL₂⟩
      rcases List.mem_map.mp hL₂ with ⟨k₂, _, rfl⟩
      by_cases hk : k₁ = k₂
      · subst hk
        exact hLk_disj k₁ p₁ hpL₁ p₂ hpL₂ (fun h => hne (by subst h; rfl))
      · rw [Finset.disjoint_left]
        intro z hz1 hz2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
        have h1 : tb z = k₁ := by rcases hz1 with rfl | rfl; exact (hLk_spec k₁ p₁ hpL₁).2.1; exact (hLk_spec k₁ p₁ hpL₁).2.2
        have h2 : tb z = k₂ := by rcases hz2 with rfl | rfl; exact (hLk_spec k₂ p₂ hpL₂).2.1; exact (hLk_spec k₂ p₂ hpL₂).2.2
        exact hk (h1.symm.trans h2)
    · ext z
      simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
      have hz : z ∈ ((Lk (tb z)).map fun p => ({p.1, p.2} : Finset _)).toFinset.biUnion id := by
        rw [hLk_bi (tb z)]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      rcases Finset.mem_biUnion.mp hz with ⟨e, he, hze⟩
      rcases List.mem_toFinset.mp he |> List.mem_map.mp with ⟨p, hp, rfl⟩
      exact ⟨{p.1, p.2}, List.mem_toFinset.mpr (List.mem_map_of_mem
        (List.mem_flatten.mpr ⟨Lk (tb z), List.mem_map_of_mem (List.mem_finRange _), hp⟩)), hze⟩
  have hfull_good : P_full ∈ GoodMatchings w' := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfull_m, fun e he a ha b hb => ?_⟩
    rcases List.mem_toFinset.mp he |> List.mem_map.mp with ⟨p, hp, rfl⟩
    rcases List.mem_flatten.mp hp with ⟨L', hL', hpL'⟩
    rcases List.mem_map.mp hL' with ⟨k, _, rfl⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    have ha_k : tb a = k := by rcases ha with rfl | rfl; exact (hLk_spec k p hpL').2.1; exact (hLk_spec k p hpL').2.2
    have hb_k : tb b = k := by rcases hb with rfl | rfl; exact (hLk_spec k p hpL').2.1; exact (hLk_spec k p hpL').2.2
    exact hω_same a b (ha_k.trans hb_k.symm)
  have hfull_zero_ω : ∀ e₁ ∈ P_full, ∀ e₂ ∈ P_full, omega (pairVec w' e₁) (pairVec w' e₂) = 0 := by
    intro e₁ h₁ e₂ h₂
    rcases List.mem_toFinset.mp h₁ |> List.mem_map.mp with ⟨p₁, hp₁, rfl⟩
    rcases List.mem_toFinset.mp h₂ |> List.mem_map.mp with ⟨p₂, hp₂, rfl⟩
    rcases List.mem_flatten.mp hp₁ with ⟨L₁, hL₁, hpL₁⟩
    rcases List.mem_map.mp hL₁ with ⟨k₁, _, rfl⟩
    rcases List.mem_flatten.mp hp₂ with ⟨L₂, hL₂, hpL₂⟩
    rcases List.mem_map.mp hL₂ with ⟨k₂, _, rfl⟩
    have hsp1 := hLk_spec k₁ p₁ hpL₁
    have hsp2 := hLk_spec k₂ p₂ hpL₂
    rcases le_total k₁ k₂ with hle | hle
    · rw [pairVec, Finset.sum_pair hsp1.1, pairVec, Finset.sum_pair hsp2.1,
        omega_add_left, omega_add_right, omega_add_right]
      have htw1 := hω_twin p₁.1 p₁.2 p₂.1 (hsp1.2.1.trans hsp1.2.2.symm) (by rw [hsp1.2.1, hsp2.2.1]; exact hle)
      have htw2 := hω_twin p₁.1 p₁.2 p₂.2 (hsp1.2.1.trans hsp1.2.2.symm) (by rw [hsp1.2.1, hsp2.2.2]; exact hle)
      rw [htw1, htw2]
      exact zmod2_add_self _
    · rw [omega_comm, pairVec, Finset.sum_pair hsp2.1, pairVec, Finset.sum_pair hsp1.1,
        omega_add_left, omega_add_right, omega_add_right]
      have htw1 := hω_twin p₂.1 p₂.2 p₁.1 (hsp2.2.1.trans hsp2.2.2.symm) (by rw [hsp2.2.1, hsp1.2.1]; exact hle)
      have htw2 := hω_twin p₂.1 p₂.2 p₁.2 (hsp2.2.1.trans hsp2.2.2.symm) (by rw [hsp2.2.1, hsp1.2.2]; exact hle)
      rw [htw1, htw2]
      exact zmod2_add_self _
  have hfold := hLall_step [] Lall rfl (by simp)
  have hsing : (GoodMatchings w').filter (fun P => P_full ⊆ P) = {P_full} := by
    ext P
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hPg, hsub⟩
      have hPm := (Finset.mem_filter.mp hPg).2.1
      exact (Finset.eq_of_subset_of_card_le hsub
        (by rw [card_of_isMatching hPm, card_of_isMatching hfull_m])).symm
    · rintro rfl; exact ⟨hfull_good, le_refl _⟩
  have hlhs_eq :
      goodTreeCount (h + 1) (fun i => w ⟨i.1, by rw [hh]; exact i.2⟩) % 2 =
      (∑ P ∈ ((GoodMatchings w').filter (fun P => (([].map fun p : Fin (2 * 2 ^ h) × Fin (2 * 2 ^ h) => ({p.1, p.2} : Finset _)).toFinset) ⊆ P)).attach,
        goodTreeCount h (fun r => pairVec w'
          (matchingEquiv (Finset.mem_filter.mp (Finset.mem_filter.mp P.2).1).2.1 r).1)) % 2 := by
    simp only [goodTreeCount]
    congr 1
    refine Finset.sum_bij (fun P _ => ⟨P.1, Finset.mem_filter.mpr ⟨P.2, by simp⟩⟩)
      (fun _ _ => Finset.mem_attach _ _)
      (fun _ _ _ _ h' => Subtype.ext (Subtype.mk.inj h'))
      (fun Q _ => ⟨⟨Q.1, (Finset.mem_filter.mp Q.2).1⟩, Finset.mem_attach _ _, rfl⟩)
      (fun _ _ => rfl)
  -- Connect `goodTreeCount (h + 1) w` with `goodTreeCount (h + 1) (fun i => w ⟨i.1, ...⟩)`
  have hgoal_eq : goodTreeCount (h + 1) (fun i : Fin (2 ^ (h + 1)) => w ⟨i.1, by rw [hh]; exact i.2⟩) % 2 = 1 := by
    rw [hlhs_eq, hfold]
    have hmem_sing : P_full ∈ (GoodMatchings w').filter (fun P => P_full ⊆ P) := by
      rw [hsing]; exact Finset.mem_singleton_self _
    have hsum_sing :
        ∑ P ∈ ((GoodMatchings w').filter (fun P => P_full ⊆ P)).attach,
          goodTreeCount h (fun r => pairVec w'
            (matchingEquiv (Finset.mem_filter.mp (Finset.mem_filter.mp P.2).1).2.1 r).1) =
        goodTreeCount h (fun r => pairVec w' (matchingEquiv hfull_m r).1) := by
      rw [Finset.sum_eq_single ⟨P_full, hmem_sing⟩]
      · intro P _ hne
        exfalso; apply hne
        exact Subtype.ext (Finset.mem_singleton.mp (hsing ▸ P.2))
      · intro h'; exact (h' (Finset.mem_attach _ _)).elim
    rw [hsum_sing]
    exact goodTreeCount_zero_omega_odd h _ (fun r₁ r₂ =>
      hfull_zero_ω _ (matchingEquiv hfull_m r₁).2 _ (matchingEquiv hfull_m r₂).2)
  exact hgoal_eq

end BGS
