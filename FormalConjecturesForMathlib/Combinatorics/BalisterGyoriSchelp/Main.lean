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

public import Mathlib.Tactic
public import FormalConjecturesForMathlib.Combinatorics.BalisterGyoriSchelp.EvenFlag
public import FormalConjecturesForMathlib.Combinatorics.BalisterGyoriSchelp.SubsetAlg
public import FormalConjecturesForMathlib.Combinatorics.BalisterGyoriSchelp.Pfaffian
public import FormalConjecturesForMathlib.Combinatorics.BalisterGyoriSchelp.Pauli
public import FormalConjecturesForMathlib.Combinatorics.BalisterGyoriSchelp.TreeParity

@[expose] public section

namespace BGS

/-- Cyclic invariance of `wordSign` for zero-sum lists in `Symp s`. -/
lemma wordSign_cyclic_zero_sum {s : ℕ} (a : Symp s) (L : List (Symp s))
    (hA : a.1 + (L.map Prod.fst).sum = 0)
    (hB : a.2 + (L.map Prod.snd).sum = 0) :
    wordSign (a :: L) = wordSign (L ++ [a]) := by
  have hL1 : (L.map Prod.fst).sum = a.1 := by
    calc (L.map Prod.fst).sum = a.1 + (a.1 + (L.map Prod.fst).sum) := by
            rw [← add_assoc, vec2_add_self, zero_add]
      _ = a.1 := by rw [hA, add_zero]
  have hL2 : (L.map Prod.snd).sum = a.2 := by
    calc (L.map Prod.snd).sum = a.2 + (a.2 + (L.map Prod.snd).sum) := by
            rw [← add_assoc, vec2_add_self, zero_add]
      _ = a.2 := by rw [hB, add_zero]
  rw [wordSign, wordSign_append, wordSign_singleton, mul_one]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hL1, hL2]

/-- Cyclic invariance of `wordSign` under rotating a `Fin k`-indexed zero-sum sequence by `1`. -/
lemma wordSign_rotate_zero_sum {s k : ℕ} (hk : 0 < k) (g : Fin k → Symp s)
    (hA : ∑ r : Fin k, (g r).1 = 0) (hB : ∑ r : Fin k, (g r).2 = 0) :
    wordSign ((List.finRange k).map g) =
      wordSign ((List.finRange k).map fun r => g (r + ⟨1 % k, Nat.mod_lt 1 hk⟩)) := by
  cases k with
  | zero => omega
  | succ m =>
      cases m with
      | zero =>
          simp [List.finRange_succ, wordSign]
      | succ m =>
          let k := m + 2
          have h1 : (⟨1 % k, Nat.mod_lt 1 (by omega)⟩ : Fin k) = ⟨1, by omega⟩ := by
            ext; simp [k]
          -- `finRange (m + 2)` = `0 :: (finRange (m + 1)).map Fin.succ`.
          let L : List (Symp s) := ((List.finRange (m + 1)).map fun r => g r.succ)
          have hlhs : (List.finRange (m + 2)).map g = g 0 :: L := by
            rw [List.finRange_succ, List.map_cons, List.map_map]
            rfl
          have hrhs : ((List.finRange (m + 2)).map fun r => g (r + ⟨1 % (m + 2), Nat.mod_lt 1 (by omega)⟩)) =
              L ++ [g 0] := by
            apply List.ext_getElem
            · simp [L]
            · intro i hi1 hi2
              simp only [List.getElem_map, List.getElem_finRange]
              by_cases him : i < m + 1
              · rw [List.getElem_append_left (by rw [List.length_map, List.length_finRange]; exact him)]
                simp only [L, List.getElem_map, List.getElem_finRange]
                congr 1
                ext
                simp only [Fin.val_add, Fin.val_succ, Nat.mod_eq_of_lt (show 1 < m + 2 by omega)]
                dsimp
                exact Nat.mod_eq_of_lt (by omega)
              · have hi_eq : i = m + 1 := by simp at hi1; omega
                subst hi_eq
                rw [List.getElem_append_right (by simp [L])]
                simp only [L, List.length_map, List.length_finRange, Nat.sub_self, List.getElem_singleton]
                congr 1
                ext
                simp only [Fin.val_add, Fin.val_zero, Nat.mod_eq_of_lt (show 1 < m + 2 by omega)]
                exact Nat.mod_self (m + 2)
          rw [hlhs, hrhs]
          refine wordSign_cyclic_zero_sum (g 0) L ?_ ?_
          · have hLsum : (L.map Prod.fst).sum = ∑ r : Fin (m + 1), (g r.succ).1 := by
              simp only [L, List.map_map]
              simpa [Function.comp_def] using (Fin.sum_univ_def (fun r : Fin (m + 1) => (g r.succ).1)).symm
            rw [hLsum, ← Fin.sum_univ_succ (fun r : Fin (m + 2) => (g r).1)]
            exact hA
          · have hLsum : (L.map Prod.snd).sum = ∑ r : Fin (m + 1), (g r.succ).2 := by
              simp only [L, List.map_map]
              simpa [Function.comp_def] using (Fin.sum_univ_def (fun r : Fin (m + 1) => (g r.succ).2)).symm
            rw [hLsum, ← Fin.sum_univ_succ (fun r : Fin (m + 2) => (g r).2)]
            exact hB

/-- Divisibility by `k`: for any `k ≥ 1` and zero-sum `f : Fin k → Symp s`, `(k : ℤ) ∣ permWordSum f`. -/
lemma dvd_permWordSum_of_zero_sum {s k : ℕ} (hk : 0 < k) (f : Fin k → Symp s)
    (hA : ∑ r : Fin k, (f r).1 = 0) (hB : ∑ r : Fin k, (f r).2 = 0) :
    (k : ℤ) ∣ permWordSum f := by
  have : NeZero k := ⟨by omega⟩
  let rot1 : Equiv.Perm (Fin k) := Equiv.addRight ⟨1 % k, Nat.mod_lt 1 hk⟩
  have hrot_inv : ∀ (σ : Equiv.Perm (Fin k)) (j : ℕ),
      wordSign ((List.finRange k).map (f ∘ (σ * rot1 ^ j))) =
      wordSign ((List.finRange k).map (f ∘ σ)) := by
    intro σ j
    induction j with
    | zero => simp
    | succ j ih =>
        rw [pow_succ, ← mul_assoc, ← ih]
        symm
        refine wordSign_rotate_zero_sum hk (f ∘ ⇑(σ * rot1 ^ j)) ?_ ?_
        · exact (Fintype.sum_equiv (σ * rot1 ^ j) _ _ (fun _ => rfl)).trans hA
        · exact (Fintype.sum_equiv (σ * rot1 ^ j) _ _ (fun _ => rfl)).trans hB
  -- Partition `Perm (Fin k)` by `σ.symm 0` (the position of `0`): every position `j : Fin k` gives the same sum!
  let i0 : Fin k := ⟨0, hk⟩
  let fixedSum : ℤ :=
    ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin k) => σ i0 = i0),
      wordSign ((List.finRange k).map (f ∘ σ))
  refine ⟨fixedSum, ?_⟩
  have hpart : permWordSum f =
      ∑ j : Fin k, ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin k) => σ j = i0),
        wordSign ((List.finRange k).map (f ∘ σ)) := by
    unfold permWordSum
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun σ : Equiv.Perm (Fin k) => σ.symm i0)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (Equiv.symm_apply_eq σ).trans eq_comm
  rw [hpart]
  have hpow : ∀ j : Fin k, (rot1 ^ j.1) i0 = j := by
    intro j
    have hstep : ∀ n : ℕ, ((rot1 ^ n) i0).1 = n % k := by
      intro n
      induction n with
      | zero => simp [i0]
      | succ n ihn =>
          rw [pow_succ', Equiv.Perm.mul_apply]
          change ((rot1 ^ n) i0 + ⟨1 % k, Nat.mod_lt 1 hk⟩).1 = (n + 1) % k
          rw [Fin.val_add, ihn]
          simp only [Nat.add_mod, Nat.mod_mod]
    ext
    rw [hstep j.1, Nat.mod_eq_of_lt j.2]
  have heach : ∀ j : Fin k,
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin k) => σ j = i0),
        wordSign ((List.finRange k).map (f ∘ σ)) = fixedSum := by
    intro j
    refine Finset.sum_bij (fun σ _ => σ * rot1 ^ j.1) ?_ ?_ ?_ ?_
    · intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      rw [Equiv.Perm.mul_apply, hpow j, hσ]
    · intro σ₁ _ σ₂ _ h; exact mul_right_cancel h
    · intro τ hτ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ
      refine ⟨τ * (rot1 ^ j.1)⁻¹, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [Equiv.Perm.mul_apply]
      have hinv : (rot1 ^ j.1)⁻¹ j = i0 := by
        apply (rot1 ^ j.1).injective
        change (rot1 ^ j.1) ((rot1 ^ j.1).symm j) = (rot1 ^ j.1) i0
        rw [Equiv.apply_symm_apply, hpow j]
      rw [hinv, hτ]
    · intro σ _; exact (hrot_inv σ j.1).symm
  simp_rw [heach, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Core theorem under the even-flag hypothesis: if every top-bit stratum of `v` has even size,
then `v` is the difference profile of a perfect matching of `Vec2 s`. -/
theorem balister_gyori_schelp_of_even_flag (s : ℕ) (hs : 2 ≤ s)
    (v : Fin (2 ^ (s - 1)) → Vec2 s)
    (hv_nz : ∀ i, v i ≠ 0)
    (hv_sum : ∑ i, v i = 0)
    (hflag : ∀ k : Fin s, Even (Finset.univ.filter (fun i => IsTopBit (v i) k)).card) :
    ∃ e : Fin (2 ^ (s - 1)) × Fin 2 ≃ Vec2 s,
      ∀ i, e (i, 0) + e (i, 1) = v i := by
  let M : ℕ := 2 ^ (s - 1)
  have hM_pos : 1 ≤ M := Nat.one_le_pow (s - 1) 2 (by norm_num)
  have hM_even : Even M := by
    have h1 : s - 1 = (s - 2) + 1 := by omega
    refine ⟨2 ^ (s - 2), ?_⟩
    simp only [M, h1, pow_succ']
    ring
  let topBit : Fin M → Fin s := fun i => Classical.choose (exists_unique_isTopBit (hv_nz i))
  have htop : ∀ i, IsTopBit (v i) (topBit i) := fun i =>
    (Classical.choose_spec (exists_unique_isTopBit (hv_nz i))).1
  let d0 : Vec2 s := stdBasis ⟨s - 1, by omega⟩
  let χ : Fin M → Vec2 s := fun i => stdBasis (topBit i)
  have hd0_dot : dot2 d0 d0 = 1 := by simp [d0, dot2_stdBasis_left, stdBasis]
  have hχ_dot : ∀ i, dot2 (χ i) (v i) = 1 := fun i => by
    rw [dot2_stdBasis_left]; exact (htop i).1
  let J : Matrix (Vec2 s) (Vec2 s) ℚ := pauliOp d0 d0
  let U : Fin M → Matrix (Vec2 s) (Vec2 s) ℚ := fun i => pauliOp (χ i) (v i)
  let W : Fin M → Matrix (Vec2 s) (Vec2 s) ℚ := fun i => J * U i
  let w : Fin M → Symp s := fun i => (d0 + χ i, d0 + v i)
  let ε : Fin M → ℤ := fun i => signInt (dot2 (χ i) d0)
  have hW_eq : ∀ i, W i = (ε i : ℚ) • pauliOp (w i).1 (w i).2 := fun i => by
    simp only [W, J, U, pauliOp_mul, ε, signInt_cast_rat, w]
  -- Pick a bijection `eV : Fin M × Fin 2 ≃ Vec2 s`:
  have hcard_eq : Fintype.card (Fin M × Fin 2) = Fintype.card (Vec2 s) := by
    simp only [Fintype.card_prod, Fintype.card_fin, Vec2, Fintype.card_pi, ZMod.card,
      Finset.prod_const, Finset.card_univ, M]
    rw [mul_comm, ← pow_succ']
    congr 1; omega
  let eV : Fin M × Fin 2 ≃ Vec2 s := Fintype.equivOfCardEq hcard_eq
  -- Build the skew-symmetric matrix `B = J + ∑ i, var i • U i` over `SubsetAlg M ℚ`:
  let B : Matrix (Fin M × Fin 2) (Fin M × Fin 2) (SubsetAlg M ℚ) := fun x y =>
    SubsetAlg.C (J (eV x) (eV y)) + ∑ i : Fin M, U i (eV x) (eV y) • SubsetAlg.var i
  have hB_skew : IsSkew B := by
    have hJsk : IsSkew J := pauliOp_isSkew hd0_dot
    have hUsk : ∀ i, IsSkew (U i) := fun i => pauliOp_isSkew (hχ_dot i)
    constructor
    · intro x y
      dsimp only [B]
      rw [hJsk.1, map_neg, neg_add, ← Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [(hUsk i).1, neg_smul]
    · intro x
      simp only [B, hJsk.2, map_zero, zero_add]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [(hUsk i).2, zero_smul]
  -- Evaluate `pfaffian M B` at `∅`: let `q := pfaffian M (J.submatrix eV eV)`.
  let Jidx : Matrix (Fin M × Fin 2) (Fin M × Fin 2) ℚ := J.submatrix eV eV
  let q : ℚ := pfaffian M Jidx
  have hJ_det : J.det = 1 ∧ q ^ 2 = 1 := by
    have hJidx_skew : IsSkew Jidx := ⟨fun x y => (pauliOp_isSkew hd0_dot).1 _ _,
      fun x => (pauliOp_isSkew hd0_dot).2 _⟩
    have hq_sq : q ^ 2 = Jidx.det := pfaffian_sq_eq_det M Jidx hJidx_skew
    have hdet_eq : Jidx.det = J.det := Matrix.det_submatrix_equiv_self eV J
    have hJ_sq : J.det ^ 2 = 1 := by
      have hmul : J * J = -1 := pauliOp_sq_neg_one hd0_dot
      have h1 : (J * J).det = (-1 : Matrix (Vec2 s) (Vec2 s) ℚ).det := congr_arg Matrix.det hmul
      rw [Matrix.det_mul, Matrix.det_neg, Matrix.det_one, mul_one] at h1
      have hcard_even : Even (Fintype.card (Vec2 s)) := by
        have hc : Fintype.card (Vec2 s) = 2 ^ s := by simp [Vec2, ZMod.card]
        rw [hc]
        refine ⟨2 ^ (s - 1), ?_⟩
        have hs1 : s = (s - 1) + 1 := by omega
        conv_lhs => rw [hs1, pow_succ']
        ring
      rw [hcard_even.neg_one_pow] at h1
      simpa [sq] using h1
    rw [hdet_eq] at hq_sq
    have hq_nonneg : 0 ≤ q ^ 2 := sq_nonneg q
    have hJ_pos : J.det = 1 := by nlinarith
    exact ⟨hJ_pos, hq_sq.trans hJ_pos⟩
  have hpfB_empty : (pfaffian M B).coeff ∅ = q := by
    let ev0 : SubsetAlg M ℚ →ₐ[ℚ] ℚ :=
      { toRingHom := SubsetAlg.evalEmpty
        commutes' := fun r => rfl }
    have hmap : B.map ev0 = Jidx := by
      ext x y
      rw [Matrix.map_apply]
      change (B x y).coeff ∅ = J (eV x) (eV y)
      dsimp only [B]
      rw [SubsetAlg.add_coeff, SubsetAlg.C_coeff, if_pos rfl, SubsetAlg.coeff_sum]
      have h0 : ∀ i : Fin M, (∅ : Finset (Fin M)) ≠ {i} := fun i h =>
        Finset.singleton_ne_empty i h.symm
      rw [Finset.sum_eq_zero (fun i _ => by simp [SubsetAlg.smul_coeff, SubsetAlg.var_coeff, h0 i]),
        add_zero]
    have := pfaffian_map ev0 M B
    rw [hmap] at this
    exact this
  -- Relate `B.det` to `(1 - Widx).det` using `(-Jidx) * B = 1 - Widx`:
  let Widx : Matrix (Fin M × Fin 2) (Fin M × Fin 2) (SubsetAlg M ℚ) := fun x y =>
    ∑ i : Fin M, W i (eV x) (eV y) • SubsetAlg.var i
  have hB_det_eq : B.det = (1 - Widx).det := by
    let negJ : Matrix (Fin M × Fin 2) (Fin M × Fin 2) (SubsetAlg M ℚ) :=
      (-Jidx).map SubsetAlg.C
    have hmul : negJ * B = 1 - Widx := by
      apply Matrix.ext
      intro x y
      rw [Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply]
      dsimp only [negJ, B, Widx, Jidx]
      simp only [Matrix.map_apply, Matrix.neg_apply, Matrix.submatrix_apply, mul_add,
        Finset.sum_add_distrib]
      have hfirst : ∑ z : Fin M × Fin 2, SubsetAlg.C (M := M) (-J (eV x) (eV z)) * SubsetAlg.C (J (eV z) (eV y)) =
          if x = y then (1 : SubsetAlg M ℚ) else 0 := by
        simp_rw [← map_mul, ← map_sum]
        have hJJ : ∑ z : Fin M × Fin 2, (-J (eV x) (eV z)) * J (eV z) (eV y) =
            if x = y then 1 else 0 := by
          have h1 : ∑ z : Vec2 s, J (eV x) z * J z (eV y) = (-1 : Matrix (Vec2 s) (Vec2 s) ℚ) (eV x) (eV y) := by
            rw [← Matrix.mul_apply, pauliOp_sq_neg_one hd0_dot]
          have h2 : ∑ z : Fin M × Fin 2, (-J (eV x) (eV z)) * J (eV z) (eV y) =
              - ∑ z : Vec2 s, J (eV x) z * J z (eV y) := by
            simp_rw [neg_mul, Finset.sum_neg_distrib]
            congr 1
            exact Fintype.sum_equiv eV _ _ (fun _ => rfl)
          rw [h2, h1, Matrix.neg_apply, Matrix.one_apply]
          by_cases hxy : x = y
          · subst hxy; simp
          · have : eV x ≠ eV y := fun h => hxy (eV.injective h)
            simp [hxy, this]
        rw [hJJ]
        by_cases hxy : x = y <;> simp [hxy]
      have hsecond : ∑ z : Fin M × Fin 2, SubsetAlg.C (-J (eV x) (eV z)) *
            ∑ i : Fin M, U i (eV z) (eV y) • SubsetAlg.var i =
          - ∑ i : Fin M, W i (eV x) (eV y) • SubsetAlg.var i := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hstep : ∑ z : Fin M × Fin 2, SubsetAlg.C (-J (eV x) (eV z)) * (U i (eV z) (eV y) • SubsetAlg.var i) =
            (- ∑ z : Vec2 s, J (eV x) z * U i z (eV y)) • SubsetAlg.var i := by
          simp_rw [SubsetAlg.C_mul_eq_smul, smul_smul, ← Finset.sum_smul]
          congr 1
          simp_rw [neg_mul, Finset.sum_neg_distrib]
          congr 1
          exact Fintype.sum_equiv eV _ _ (fun _ => rfl)
        rw [hstep, neg_smul]
        congr 2
      rw [hfirst, hsecond, sub_eq_add_neg]
    have hdet_negJ : negJ.det = 1 := by
      have h1 : negJ.det = SubsetAlg.C (-Jidx).det := by
        simpa [negJ] using (RingHom.map_det SubsetAlg.C (-Jidx)).symm
      rw [h1, Matrix.det_neg, Fintype.card_prod, Fintype.card_fin, pow_mul]
      have hneg1 : ((-1 : ℚ) ^ M) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      dsimp only [Jidx]
      rw [Fintype.card_fin, hneg1, one_mul, Matrix.det_submatrix_equiv_self, hJ_det.1, map_one]
    have hdet_mul := congr_arg Matrix.det hmul
    rw [Matrix.det_mul, hdet_negJ, one_mul] at hdet_mul
    exact hdet_mul
  -- By Jacobi's identity `SubsetAlg.det_one_sub_eq_sexp` + unique square root:
  -- `q • pfaffian M B = SubsetAlg.sexp L_half`.
  have hW_nilp : ∀ x y, (Widx x y).coeff ∅ = 0 := fun x y => by
    simp only [Widx, SubsetAlg.coeff_sum, SubsetAlg.smul_coeff, SubsetAlg.var_coeff]
    refine Finset.sum_eq_zero fun i _ => ?_
    have : (∅ : Finset (Fin M)) ≠ {i} := fun h => Finset.singleton_ne_empty i h.symm
    simp [this]
  let L_half : SubsetAlg M ℚ :=
    - (2 : ℚ)⁻¹ • ∑ k ∈ Finset.range M, ((k + 1 : ℕ) : ℚ)⁻¹ • (Widx ^ (k + 1)).trace
  have hL_empty : L_half.coeff ∅ = 0 := by
    simp only [L_half, SubsetAlg.smul_coeff, SubsetAlg.coeff_sum]
    rw [mul_eq_zero]; right
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [Matrix.trace, SubsetAlg.coeff_sum, mul_eq_zero]; right
    refine Finset.sum_eq_zero fun x _ => ?_
    exact SubsetAlg.matrix_pow_coeff_eq_zero_of_card_lt hW_nilp (k + 1) x x ∅ (by simp)
  have hpf_eq_sexp : q • pfaffian M B = SubsetAlg.sexp L_half := by
    apply SubsetAlg.eq_of_sq_eq_of_coeff_empty_eq_one
    · rw [SubsetAlg.smul_coeff, hpfB_empty, ← sq, hJ_det.2]
    · exact SubsetAlg.sexp_coeff_empty hL_empty
    · rw [sq, sq, ← SubsetAlg.sexp_add hL_empty hL_empty]
      have h2L : L_half + L_half =
          - ∑ k ∈ Finset.range M, ((k + 1 : ℕ) : ℚ)⁻¹ • (Widx ^ (k + 1)).trace := by
        simp only [L_half, ← neg_add, ← add_smul]
        norm_num
      rw [h2L, ← SubsetAlg.det_one_sub_eq_sexp Widx hW_nilp, ← hB_det_eq,
        ← pfaffian_sq_eq_det M B hB_skew, ← sq]
      rw [smul_pow, hJ_det.2, one_smul]
  -- Compute `L_half.coeff S` for every nonempty `S : Finset (Fin M)`!
  have hL_coeff : ∀ (S : Finset (Fin M)) (hS : S ≠ ∅),
      let k := S.card
      let eS : Fin k ≃ {i // i ∈ S} := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
      L_half.coeff S =
        if (∑ i ∈ S, (w i).1 = 0 ∧ ∑ i ∈ S, (w i).2 = 0) then
          - ((2 * k : ℚ)⁻¹) * (2 ^ s : ℚ) * (∏ i ∈ S, (ε i : ℚ)) *
            (permWordSum (fun r : Fin k => w (eS r).1) : ℚ)
        else 0 := by
    intro S hS
    let k := S.card
    let eS : Fin k ≃ {i // i ∈ S} := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
    have hk_pos : 1 ≤ k := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS)
    have hk_le : k ≤ M := by
      calc k = S.card := rfl
        _ ≤ (Finset.univ : Finset (Fin M)).card := Finset.card_le_univ S
        _ = M := by simp
    -- In `L_half`, only the `k - 1` term in `range M` has `S.card = (k - 1) + 1`:
    have htr_eq : ∀ j ∈ Finset.range M,
        ((Widx ^ (j + 1)).trace).coeff S =
          if j + 1 = k then
            ∑ π : Fin k ≃ {i // i ∈ S}, (((List.finRange k).map fun r => W (π r).1).prod).trace
          else 0 := by
      intro j _
      rw [Matrix.trace, SubsetAlg.coeff_sum]
      let W' : Fin M → Matrix (Fin M × Fin 2) (Fin M × Fin 2) ℚ :=
        fun i => (W i).submatrix eV eV
      have hWidx_eq : Widx = Matrix.of fun x y => ∑ i : Fin M, W' i x y • SubsetAlg.var i := rfl
      have hpow_c : ∀ x : Fin M × Fin 2, ((Widx ^ (j + 1)) x x).coeff S =
          if S.card = j + 1 then
            ∑ π : Fin (j + 1) ≃ {i // i ∈ S},
              (((List.finRange (j + 1)).map fun r => W' (π r).1).prod) x x
          else 0 := fun x => by
        rw [hWidx_eq]
        exact matrix_linear_pow_coeff W' (j + 1) x x S
      simp only [Matrix.diag_apply]
      rw [Finset.sum_congr rfl fun x _ => hpow_c x]
      by_cases hjk : j + 1 = k
      · rw [if_pos hjk]
        have hif : ∀ x : Fin M × Fin 2,
            (if S.card = j + 1 then
              ∑ π : Fin (j + 1) ≃ {i // i ∈ S},
                (((List.finRange (j + 1)).map fun r => W' (π r).1).prod) x x
            else 0) =
            ∑ π : Fin (j + 1) ≃ {i // i ∈ S},
              (((List.finRange (j + 1)).map fun r => W' (π r).1).prod) x x :=
          fun _ => if_pos hjk.symm
        rw [Finset.sum_congr rfl fun x _ => hif x, Finset.sum_comm]
        have hsub_prod : ∀ (L : List (Matrix (Vec2 s) (Vec2 s) ℚ)),
            (L.map fun A => A.submatrix eV eV).prod = L.prod.submatrix eV eV := by
          intro L
          induction L with
          | nil =>
              ext x y
              by_cases hxy : x = y
              · subst hxy; simp
              · simp [hxy, eV.injective.ne hxy]
          | cons A L ih =>
              rw [List.map_cons, List.prod_cons, List.prod_cons, ih]
              ext x y
              simp only [Matrix.mul_apply, Matrix.submatrix_apply]
              exact Fintype.sum_equiv eV _ _ (fun _ => rfl)
        have htr_cast : ∀ (n m : ℕ) (hnm : n = m),
            (∑ π : Fin n ≃ {i // i ∈ S},
              ∑ x : Fin M × Fin 2, (((List.finRange n).map fun r => W' (π r).1).prod) x x) =
            ∑ π : Fin m ≃ {i // i ∈ S},
              (((List.finRange m).map fun r => W (π r).1).prod).trace := by
          intro n m hnm; subst hnm
          refine Finset.sum_congr rfl fun π _ => ?_
          have hlist_eq : ((List.finRange n).map fun r => W' (π r).1) =
              (((List.finRange n).map fun r => W (π r).1).map fun A => A.submatrix eV eV) := by
            rw [List.map_map]; rfl
          rw [hlist_eq, hsub_prod]
          exact Fintype.sum_equiv eV _ _ (fun _ => rfl)
        exact htr_cast (j + 1) k hjk
      · rw [if_neg hjk]
        have hne : S.card ≠ j + 1 := Ne.symm hjk
        rw [Finset.sum_congr rfl fun x _ => if_neg hne, Finset.sum_const_zero]
    have hL_eval : L_half.coeff S =
        - (2 : ℚ)⁻¹ * ((k : ℚ)⁻¹ *
          ∑ π : Fin k ≃ {i // i ∈ S}, (((List.finRange k).map fun r => W (π r).1).prod).trace) := by
      simp only [L_half, SubsetAlg.smul_coeff, SubsetAlg.coeff_sum]
      congr 2
      rw [Finset.sum_eq_single (k - 1)]
      · have hk1 : k - 1 + 1 = k := by omega
        rw [htr_eq (k - 1) (Finset.mem_range.mpr (by omega)), if_pos hk1, hk1]
      · intro j hj hne
        have hjk : j + 1 ≠ k := by omega
        rw [htr_eq j hj, if_neg hjk, mul_zero]
      · intro h; exact (h (Finset.mem_range.mpr (by omega))).elim
    rw [hL_eval]
    -- Compute `(((List.finRange k).map fun r => W (π r).1).prod).trace` for each `π : Fin k ≃ {i // i ∈ S}`!
    have hprod_tr : ∀ π : Fin k ≃ {i // i ∈ S},
        (((List.finRange k).map fun r => W (π r).1).prod).trace =
          if (∑ i ∈ S, (w i).1 = 0 ∧ ∑ i ∈ S, (w i).2 = 0) then
            (2 ^ s : ℚ) * (∏ i ∈ S, (ε i : ℚ)) *
              (wordSign ((List.finRange k).map fun r => w (π r).1) : ℚ)
          else 0 := by
      intro π
      have hlist_smul : ∀ (L : List (Fin M)),
          (L.map W).prod = (L.map fun i => (ε i : ℚ)).prod •
            (L.map fun i => pauliOp (w i).1 (w i).2).prod := by
        intro L
        induction L with
        | nil => simp
        | cons i L ih =>
            rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons,
              List.map_cons, List.prod_cons, hW_eq i, ih, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      have hmap_W : ((List.finRange k).map fun r => W (π r).1) =
          (((List.finRange k).map fun r => (π r).1).map W) := by rw [List.map_map]; rfl
      rw [hmap_W, hlist_smul, Matrix.trace_smul, smul_eq_mul]
      have hmap_pauli : (((List.finRange k).map fun r => (π r).1).map fun i => pauliOp (w i).1 (w i).2) =
          (((List.finRange k).map fun r => w (π r).1).map fun u => pauliOp u.1 u.2) := by
        rw [List.map_map, List.map_map]; rfl
      rw [hmap_pauli, list_pauliOp_prod, Matrix.trace_smul, smul_eq_mul, pauliOp_trace]
      have hsum1 : (((List.finRange k).map fun r => w (π r).1).map Prod.fst).sum = ∑ i ∈ S, (w i).1 := by
        rw [List.map_map]
        have h1 := (Fin.sum_univ_def (fun r : Fin k => (w (π r).1).1)).symm
        rw [show (Prod.fst ∘ fun r : Fin k => w (π r).1) = (fun r : Fin k => (w (π r).1).1) from rfl, h1]
        rw [← Finset.sum_attach S]
        exact Fintype.sum_equiv π _ _ (fun _ => rfl)
      have hsum2 : (((List.finRange k).map fun r => w (π r).1).map Prod.snd).sum = ∑ i ∈ S, (w i).2 := by
        rw [List.map_map]
        have h1 := (Fin.sum_univ_def (fun r : Fin k => (w (π r).1).2)).symm
        rw [show (Prod.snd ∘ fun r : Fin k => w (π r).1) = (fun r : Fin k => (w (π r).1).2) from rfl, h1]
        rw [← Finset.sum_attach S]
        exact Fintype.sum_equiv π _ _ (fun _ => rfl)
      have hprod_eps : (((List.finRange k).map fun r => (π r).1).map fun i => (ε i : ℚ)).prod =
          ∏ i ∈ S, (ε i : ℚ) := by
        rw [List.map_map]
        have h1 := (Fin.prod_univ_def (fun r : Fin k => (ε (π r).1 : ℚ))).symm
        rw [show ((fun i => (ε i : ℚ)) ∘ fun r : Fin k => (π r).1) = (fun r : Fin k => (ε (π r).1 : ℚ)) from rfl, h1]
        rw [← Finset.prod_attach S]
        exact Fintype.prod_equiv π _ _ (fun _ => rfl)
      rw [hsum1, hsum2, hprod_eps]
      split_ifs
      · ring
      · simp
    simp_rw [hprod_tr]
    by_cases hzero : ∑ i ∈ S, (w i).1 = 0 ∧ ∑ i ∈ S, (w i).2 = 0
    · rw [if_pos hzero]
      simp only [if_pos hzero, ← Finset.mul_sum]
      have hperm_eq : ∑ π : Fin k ≃ {i // i ∈ S},
            (wordSign ((List.finRange k).map fun r => w (π r).1) : ℚ) =
          (permWordSum (fun r : Fin k => w (eS r).1) : ℚ) := by
        unfold permWordSum
        rw [Int.cast_sum]
        symm
        refine Fintype.sum_equiv (Equiv.equivCongr (Equiv.refl (Fin k)) eS) _ _ fun σ => ?_
        rfl
      rw [hperm_eq]
      rw [mul_inv]
      ring
    · rw [if_neg hzero]
      simp [hzero]
  -- Verify proper subset divisibility (`2 ^ |S| ∣ L_half.coeff S` in `ℤ`)!
  have hproper : ∀ S : Finset (Fin M), S ≠ ∅ → S ≠ Finset.univ →
      ∃ z : ℤ, L_half.coeff S = ((2 : ℤ) ^ S.card * z : ℚ) := by
    intro S hS hSnu
    rw [hL_coeff S hS]
    by_cases hzero : ∑ i ∈ S, (w i).1 = 0 ∧ ∑ i ∈ S, (w i).2 = 0
    · rw [if_pos hzero]
      let k := S.card
      let eS : Fin k ≃ {i // i ∈ S} := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
      let fS : Fin k → Symp s := fun r => w (eS r).1
      have hk_pos : 1 ≤ k := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS)
      have hk_lt : k < 2 ^ (s - 1) := by
        have hssub : S ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ S, hSnu⟩
        have := Finset.card_lt_card hssub
        simpa [M] using this
      have hA0 : ∑ r : Fin k, (fS r).1 = 0 := by
        have h1 := hzero.1
        rw [← Finset.sum_attach S] at h1
        exact (Fintype.sum_equiv eS _ _ (fun _ => rfl)).trans h1
      have hB0 : ∑ r : Fin k, (fS r).2 = 0 := by
        have h2 := hzero.2
        rw [← Finset.sum_attach S] at h2
        exact (Fintype.sum_equiv eS _ _ (fun _ => rfl)).trans h2
      -- Combine `k ∣ permWordSum fS` and `2 ^ v2Fact k ∣ permWordSum fS`!
      rcases dvd_permWordSum_of_zero_sum hk_pos fS hA0 hB0 with ⟨dS, hdS⟩
      rcases two_pow_v2Fact_dvd_permWordSum k fS with ⟨tS, htS⟩
      rcases exists_odd_factor k hk_pos with ⟨q_odd, hkq, hodd⟩
      have hineq : k + v2Nat k ≤ (s - 1) + v2Fact k := proper_subset_v2_ineq (s - 1) k hk_pos hk_lt
      -- Show `2 ^ k ∣ 2 ^ (s - 1) * dS` in `ℤ`:
      -- Multiply by `q_odd`: `q_odd * (2 ^ (s - 1) * dS) = 2 ^ (s - 1 - v2Nat k + v2Fact k) * tS`!
      have hdvd_mul : ((2 : ℤ) ^ k) ∣ (q_odd : ℤ) * ((2 : ℤ) ^ (s - 1) * dS) := by
        have hrel : (2 : ℤ) ^ v2Nat k * ((q_odd : ℤ) * ((2 : ℤ) ^ (s - 1) * dS)) =
            (2 : ℤ) ^ ((s - 1) + v2Fact k) * tS := by
          have hkqZ : (k : ℤ) = (2 : ℤ) ^ v2Nat k * (q_odd : ℤ) := by exact_mod_cast hkq
          calc (2 : ℤ) ^ v2Nat k * ((q_odd : ℤ) * ((2 : ℤ) ^ (s - 1) * dS))
              = (2 : ℤ) ^ (s - 1) * ((2 : ℤ) ^ v2Nat k * (q_odd : ℤ) * dS) := by ring
            _ = (2 : ℤ) ^ (s - 1) * ((k : ℤ) * dS) := by rw [hkqZ]
            _ = (2 : ℤ) ^ (s - 1) * permWordSum fS := by rw [hdS]
            _ = (2 : ℤ) ^ (s - 1) * ((2 : ℤ) ^ v2Fact k * tS) := by rw [htS]
            _ = (2 : ℤ) ^ ((s - 1) + v2Fact k) * tS := by rw [pow_add]; ring
        have hsplit : (s - 1) + v2Fact k = v2Nat k + k + ((s - 1) + v2Fact k - (k + v2Nat k)) := by omega
        rw [hsplit, pow_add, pow_add] at hrel
        have hcancel : (q_odd : ℤ) * ((2 : ℤ) ^ (s - 1) * dS) =
            (2 : ℤ) ^ k * ((2 : ℤ) ^ ((s - 1) + v2Fact k - (k + v2Nat k)) * tS) := by
          have hne : ((2 : ℤ) ^ v2Nat k) ≠ 0 := by positivity
          apply mul_left_cancel₀ hne
          linarith
        exact ⟨_, hcancel⟩
      have hcop : IsCoprime ((2 : ℤ) ^ k) (q_odd : ℤ) := by
        have h2q : IsCoprime (2 : ℤ) (q_odd : ℤ) := by
          refine ⟨- (q_odd / 2 : ℤ), 1, ?_⟩
          omega
        exact h2q.pow_left
      rcases hcop.dvd_of_dvd_mul_left hdvd_mul with ⟨z0, hz0⟩
      refine ⟨- (∏ i ∈ S, ε i) * z0, ?_⟩
      have hk_ne : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have h2s : (2 ^ s : ℚ) = 2 * (2 ^ (s - 1) : ℚ) := by
        have hs1 : s = (s - 1) + 1 := by omega
        conv_lhs => rw [hs1, pow_succ']
      rw [h2s, hdS]
      push_cast
      have hz0Q : ((2 : ℚ) ^ (s - 1)) * (dS : ℚ) = ((2 : ℚ) ^ k) * (z0 : ℚ) := by exact_mod_cast hz0
      calc -((2 * (k : ℚ))⁻¹) * (2 * 2 ^ (s - 1)) * (∏ i ∈ S, (ε i : ℚ)) * ((k : ℚ) * (dS : ℚ))
          = - (∏ i ∈ S, (ε i : ℚ)) * ((2 ^ (s - 1) : ℚ) * (dS : ℚ)) := by
              field_simp [hk_ne]
        _ = - (∏ i ∈ S, (ε i : ℚ)) * ((2 ^ k : ℚ) * (z0 : ℚ)) := by rw [hz0Q]
        _ = (2 ^ k : ℚ) * (-(∏ i ∈ S, (ε i : ℚ)) * (z0 : ℚ)) := by ring
    · rw [if_neg hzero]; exact ⟨0, by simp⟩
  -- Verify full set `S = Finset.univ` (`L_half.coeff univ = 2^(M - 1) * z_odd` with `z_odd` odd)!
  have hfull : ∃ z : ℤ, L_half.coeff Finset.univ = ((2 : ℤ) ^ (M - 1) * z : ℚ) ∧ z % 2 = 1 := by
    have hU_ne : (Finset.univ : Finset (Fin M)) ≠ ∅ := by
      intro h
      have := congr_arg Finset.card h
      simp only [Finset.card_univ, Fintype.card_fin, Finset.card_empty] at this
      omega
    rw [hL_coeff Finset.univ hU_ne]
    -- Show `∑ i, (w i).1 = 0` and `∑ i, (w i).2 = 0`:
    have hsum_d0 : ∑ _i : Fin M, d0 = 0 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      rcases hM_even with ⟨m, hm⟩
      rw [hm, add_nsmul, vec2_add_self]
    have hsum_chi : ∑ i : Fin M, χ i = 0 := by
      ext j
      rw [Finset.sum_apply]
      have h1 : ∑ i : Fin M, χ i j =
          ((Finset.univ.filter (fun i : Fin M => IsTopBit (v i) j)).card : ZMod 2) := by
        rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hij : IsTopBit (v i) j
        · have htb : topBit i = j := ((Classical.choose_spec (exists_unique_isTopBit (hv_nz i))).2 j hij).symm
          simp [χ, stdBasis, hij, htb]
        · have htb : topBit i ≠ j := fun h => hij (h ▸ htop i)
          simp [χ, stdBasis, hij, Ne.symm htb]
      rcases hflag j with ⟨m, hm⟩
      rw [h1, hm]
      push_cast
      exact zmod2_add_self _
    have hzero : ∑ i : Fin M, (w i).1 = 0 ∧ ∑ i : Fin M, (w i).2 = 0 := by
      constructor
      · simp only [w, Finset.sum_add_distrib, hsum_d0, hsum_chi, add_zero]
      · simp only [w, Finset.sum_add_distrib, hsum_d0, zero_add]
        exact hv_sum
    rw [if_pos hzero]
    have hcard_u : (Finset.univ : Finset (Fin M)).card = M := by simp
    have hperm_eq : permWordSum (fun r : Fin (Finset.univ : Finset (Fin M)).card =>
          w (((Fintype.equivFinOfCardEq (Fintype.card_coe Finset.univ)).symm) r).1) =
        permWordSum w := by
      let e1 : Fin (Finset.univ : Finset (Fin M)).card ≃ Fin M :=
        (Fintype.equivFinOfCardEq (Fintype.card_coe Finset.univ)).symm.trans
          (Equiv.subtypeUnivEquiv Finset.mem_univ)
      let e2 : Fin (Finset.univ : Finset (Fin M)).card ≃ Fin M := finCongr hcard_u
      have h1 : permWordSum (fun r => w (e1 r)) = permWordSum (w ∘ (e2.symm.trans e1)) := by
        unfold permWordSum
        refine Fintype.sum_equiv (Equiv.permCongr e2) _ _ fun σ => ?_
        congr 1
        apply List.ext_getElem
        · simp
        · intro i h1 h2
          simp only [List.getElem_map, List.getElem_finRange, Function.comp_apply,
            Equiv.trans_apply, Equiv.permCongr_apply, Equiv.symm_apply_apply]
          congr 2
      rw [show (fun r => w (((Fintype.equivFinOfCardEq (Fintype.card_coe Finset.univ)).symm) r).1) =
          (fun r => w (e1 r)) from rfl, h1]
      exact permWordSum_comp_equiv w (e2.symm.trans e1)
    rw [hperm_eq]
    rcases permWordSum_pow_two_mod_two (s - 1) w with ⟨z0, hz0, hmod0⟩
    have hodd_gt : goodTreeCount (s - 1) w % 2 = 1 := goodTreeCount_even_flag_odd hs v hv_nz hflag
    have hz0_odd : z0 % 2 = 1 := by omega
    have hprod_eps : (∏ i : Fin M, ε i) = 1 ∨ (∏ i : Fin M, ε i) = -1 := by
      have : ∀ (S : Finset (Fin M)), (∏ i ∈ S, ε i) = 1 ∨ (∏ i ∈ S, ε i) = -1 := by
        intro S
        induction S using Finset.induction_on with
        | empty => left; simp
        | insert a S ha ih =>
            rw [Finset.prod_insert ha]
            rcases signInt_abs_one (dot2 (χ a) d0) with h1 | h1 <;> rcases ih with h2 | h2 <;> simp [ε, h1, h2]
      exact this Finset.univ
    refine ⟨- (∏ i : Fin M, ε i) * z0, ?_, ?_⟩
    · rw [hcard_u, hz0]
      have h2M : (2 * (M : ℚ)) = (2 ^ s : ℚ) := by
        have hs1 : s = (s - 1) + 1 := by omega
        simp only [M]
        conv_rhs => rw [hs1, pow_succ']
        push_cast; ring
      have h2s_ne : (2 ^ s : ℚ) ≠ 0 := by positivity
      rw [h2M]
      push_cast
      field_simp [h2s_ne]
      ring
    · rcases hprod_eps with h1 | h1
      · rw [h1]; omega
      · rw [h1]; omega
  -- Apply `sexp_coeff_univ_ne_zero_of_v2_domination` -> `(pfaffian M B).coeff Finset.univ ≠ 0`!
  have hsexp_ne : (SubsetAlg.sexp L_half).coeff Finset.univ ≠ 0 :=
    sexp_coeff_univ_ne_zero_of_v2_domination hM_pos L_half hL_empty hproper hfull
  have hpf_ne : (pfaffian M B).coeff Finset.univ ≠ 0 := by
    intro h0
    apply hsexp_ne
    rw [← hpf_eq_sexp, SubsetAlg.smul_coeff, h0, mul_zero]
  -- Extract the matching `e : Fin M × Fin 2 ≃ Vec2 s`!
  rcases exists_matching_of_pfaffian_coeff_univ_ne_zero eV J U hpf_ne with ⟨e, he⟩
  exact ⟨e, fun i => pauliOp_ne_zero_imp_add_eq (he i)⟩

/-- **The Balister–Győri–Schelp conjecture**:
for `s ≥ 2`, every zero-sum list of `2 ^ (s - 1)` nonzero vectors in `(ZMod 2)^s`
is the prescribed-difference profile of a perfect matching of `(ZMod 2)^s`. -/
theorem balister_gyori_schelp_conjecture (s : ℕ) (hs : 2 ≤ s)
    (v : Fin (2 ^ (s - 1)) → Vec2 s)
    (hv_nonzero : ∀ i, v i ≠ 0)
    (hv_sum : ∑ i, v i = 0) :
    ∃ e : Fin (2 ^ (s - 1)) × Fin 2 ≃ Vec2 s,
      ∀ i, e (i, 0) + e (i, 1) = v i := by
  have heven : Even (Fintype.card (Fin (2 ^ (s - 1)))) := by
    rw [Fintype.card_fin]
    refine ⟨2 ^ (s - 2), ?_⟩
    have h1 : s - 1 = (s - 2) + 1 := by omega
    rw [h1, pow_succ']
    ring
  rcases exists_even_flag_std s heven v hv_nonzero with ⟨L, hL⟩
  let v' : Fin (2 ^ (s - 1)) → Vec2 s := fun i => L (v i)
  have hv'_nz : ∀ i, v' i ≠ 0 := fun i h => hv_nonzero i (L.injective (h.trans (map_zero L).symm))
  have hv'_sum : ∑ i, v' i = 0 := by
    simp only [v', ← map_sum, hv_sum, map_zero]
  rcases balister_gyori_schelp_of_even_flag s hs v' hv'_nz hv'_sum hL with ⟨e', he'⟩
  refine ⟨e'.trans L.symm.toEquiv, fun i => ?_⟩
  simp only [Equiv.trans_apply, LinearEquiv.coe_toEquiv]
  rw [← map_add, he' i]
  exact L.symm_apply_apply (v i)

end BGS
