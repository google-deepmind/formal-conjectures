module

public import Mathlib

@[expose] public section


namespace FormalConjecturesForMathlib.SICInformationTheory

open Complex

noncomputable section

/- ====================================================================
   1.  Basic Types – the Weyl–Heisenberg group in dimension d
   ==================================================================== -/

/-- The d-th root of unity. -/
def omega_d (d : ℕ) : ℂ := exp (2 * Real.pi * Complex.I / d)

/-- Shift operator  X_d v (k) = v(k-1 mod d).
    (k.val + d - 1) % d, NOT (k.val - 1) % d: Nat subtraction truncates at 0, which
    would fix index 0 instead of wrapping it to d-1 — not a shift, and D_ah built on
    it would not be the Weyl–Heisenberg displacement. -/
def X_d (d : ℕ) (v : Fin d → ℂ) (k : Fin d) : ℂ :=
  v ⟨(k.val + d - 1) % d, Nat.mod_lt _ k.pos⟩

/-- Phase operator  Z_d v (k) = ω_d^k · v(k). -/
def Z_d (d : ℕ) (v : Fin d → ℂ) (k : Fin d) : ℂ :=
  omega_d d ^ (k : ℕ) * v k

/-- Weyl–Heisenberg displacement operator D_{a,b,t} = ω^t X^a Z^b. -/
def D_ah (d : ℕ) (a b t : Fin d) : (Fin d → ℂ) → (Fin d → ℂ) :=
  fun v k => omega_d d ^ (t : ℕ) *
    (Nat.iterate (X_d d) (a : ℕ) (Nat.iterate (Z_d d) (b : ℕ) v)) k

/-- The Weyl–Heisenberg group (projective representation). -/
def WH_d (d : ℕ) : Set ((Fin d → ℂ) → (Fin d → ℂ)) :=
  { W | ∃ a b t : Fin d, W = D_ah d a b t }

/-- Inner product on ℂ^d (antilinear in second argument). -/
def wh_inner (d : ℕ) (v w : Fin d → ℂ) : ℂ :=
  ∑ k : Fin d, v k * star (w k)

/-- Squared norm. -/
def wh_normSq (d : ℕ) (v : Fin d → ℂ) : ℝ :=
  (wh_inner d v v).re

/- ====================================================================
   2.  SIC-POVM definition
   ==================================================================== -/

/-- A unit fiducial vector generating a Weyl–Heisenberg covariant SIC-POVM:
    ‖ψ‖² = 1 and every non-identity WH overlap has |⟨ψ|D_{a,b}ψ⟩|² = 1/(d+1),
    stated rationally as (d+1)·‖⟨ψ|D_{a,b}ψ⟩‖² = 1.

    CONVENTION FIX (2026-07-03): the previous statement paired
    `wh_normSq d fiducial = d` with `‖wh_inner …‖ = 1`, which is UNSATISFIABLE:
    the WH displacements are an orthogonal operator basis, so
    ∑_{a,b} |⟨ψ|D_{a,b}ψ⟩|² = d·‖ψ‖⁴ (= 1728 for d = 12, ‖ψ‖² = 12), while the
    old fields forced the sum d² + (d²−1)·1 = 287. No vector satisfies both, so
    the old `crystal_forces_d12_sic` asserted a falsehood and the old shadow
    axioms were jointly inconsistent with a formalizable Mathlib fact. The unit
    convention below is the standard one, matches the 1500-digit fiducial data,
    and is what `SIC_D12_Norm` (∑|z_k|² = 1) and `SIC_D12_Equiangularity`
    (13·|O_{a,b}|² = 1) machine-check. Sanity: 1 + (d²−1)/(d+1) = d = d·‖ψ‖⁴. -/
structure IsSICPOVM (d : ℕ) [NeZero d] (fiducial : Fin d → ℂ) : Prop where
  norm_eq    : wh_normSq d fiducial = 1
  equiangular : ∀ (a b : Fin d), (a, b) ≠ (0, 0) →
    ((d : ℝ) + 1) * ‖wh_inner d fiducial (D_ah d a b 0 fiducial)‖ ^ 2 = 1

/-- A Weyl–Heisenberg covariant SIC-POVM exists in dimension d. -/
def SICPOVM_Exists (d : ℕ) [NeZero d] : Prop :=
  ∃ fiducial : Fin d → ℂ, IsSICPOVM d fiducial



lemma omega_d_eq (d : ℕ) :
    omega_d d = Complex.exp (((2 * Real.pi / d : ℝ) : ℂ) * Complex.I) := by
  unfold omega_d
  congr 1
  push_cast
  ring

lemma omega_d_norm (d : ℕ) : ‖omega_d d‖ = 1 := by
  rw [omega_d_eq]
  exact Complex.norm_exp_ofReal_mul_I _

lemma omega_d_mul_star (d n : ℕ) :
    omega_d d ^ n * star (omega_d d ^ n) = 1 := by
  have hn : ‖omega_d d ^ n‖ = 1 := by
    rw [norm_pow, omega_d_norm, one_pow]
  rw [show star (omega_d d ^ n) = starRingEnd ℂ (omega_d d ^ n) from rfl,
    Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]
  norm_num

lemma omega_d_pow_d (d : ℕ) [NeZero d] : omega_d d ^ d = 1 := by
  rw [omega_d_eq, ← Complex.exp_nat_mul]
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have harg : (d : ℂ) * (((2 * Real.pi / d : ℝ) : ℂ) * Complex.I) =
      2 * Real.pi * Complex.I := by
    push_cast
    field_simp [hd]
  rw [harg, Complex.exp_two_pi_mul_I]

lemma omega_d_pow_eq_of_modEq {d m n : ℕ} [NeZero d] (h : m ≡ n [MOD d]) :
    omega_d d ^ m = omega_d d ^ n := by
  have hmod : ∀ x : ℕ, omega_d d ^ x = omega_d d ^ (x % d) := by
    intro x
    conv_lhs => rw [← Nat.div_add_mod x d]
    rw [pow_add, pow_mul, omega_d_pow_d, one_pow, one_mul]
  rw [hmod m, hmod n, h]

def shiftIdx (d a : ℕ) [NeZero d] (k : Fin d) : Fin d :=
  ⟨(k.val + a * (d - 1)) % d, Nat.mod_lt _ (NeZero.pos d)⟩

def shiftEquiv (d a : ℕ) [NeZero d] : Fin d ≃ Fin d where
  toFun := shiftIdx d a
  invFun k := ⟨(k.val + a) % d, Nat.mod_lt _ (NeZero.pos d)⟩
  left_inv k := by
    ext
    dsimp [shiftIdx]
    have hd : 1 ≤ d := NeZero.pos d
    rw [Nat.mod_add_mod]
    have h : k.val + a * (d - 1) + a = k.val + a * d := by
      calc
        k.val + a * (d - 1) + a = k.val + (a * (d - 1) + a * 1) := by rw [mul_one, add_assoc]
        _ = k.val + a * (d - 1 + 1) := by rw [← mul_add]
        _ = k.val + a * d := by
          congr 2
          omega
    rw [h, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt k.isLt]
  right_inv k := by
    ext
    dsimp [shiftIdx]
    have hd : 1 ≤ d := NeZero.pos d
    rw [Nat.mod_add_mod]
    have h : k.val + a + a * (d - 1) = k.val + a * d := by
      calc
        k.val + a + a * (d - 1) = k.val + (a * 1 + a * (d - 1)) := by rw [mul_one, add_assoc]
        _ = k.val + a * (1 + (d - 1)) := by rw [← mul_add]
        _ = k.val + a * d := by
          congr 2
          omega
    rw [h, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt k.isLt]

lemma iterate_Z_d (d b : ℕ) (v : Fin d → ℂ) (k : Fin d) :
    Nat.iterate (Z_d d) b v k = omega_d d ^ (b * k.val) * v k := by
  induction b generalizing k with
  | zero => simp
  | succ b ih =>
    rw [Function.iterate_succ_apply', Z_d, ih, add_mul, one_mul, pow_add]
    ring

lemma iterate_X_d (d a : ℕ) [NeZero d] (u : Fin d → ℂ) (k : Fin d) :
    Nat.iterate (X_d d) a u k = u (shiftIdx d a k) := by
  induction a generalizing k with
  | zero =>
    simp [shiftIdx, Nat.mod_eq_of_lt k.isLt]
  | succ a ih =>
    rw [Function.iterate_succ_apply', X_d, ih]
    congr 1
    ext
    dsimp [shiftIdx]
    have hd : 1 ≤ d := NeZero.pos d
    have h1 : k.val + d - 1 = k.val + (d - 1) := by omega
    rw [Nat.mod_add_mod, h1, add_assoc]
    have h2 : d - 1 + a * (d - 1) = (a + 1) * (d - 1) := by
      rw [add_comm, ← Nat.succ_mul]
    rw [h2]

lemma D_ah_zero_apply (d : ℕ) [NeZero d] (a b : Fin d) (v : Fin d → ℂ) (k : Fin d) :
    D_ah d a b 0 v k = omega_d d ^ (b.val * (shiftIdx d a.val k).val) * v (shiftIdx d a.val k) := by
  unfold D_ah
  rw [Fin.val_zero, pow_zero, one_mul, iterate_X_d, iterate_Z_d]

lemma wh_normSq_D_ah (d : ℕ) [NeZero d] (a b : Fin d) (ψ : Fin d → ℂ) :
    wh_normSq d (D_ah d a b 0 ψ) = wh_normSq d ψ := by
  unfold wh_normSq wh_inner
  congr 1
  have hterm : ∀ k : Fin d, D_ah d a b 0 ψ k * star (D_ah d a b 0 ψ k) =
      ψ (shiftIdx d a.val k) * star (ψ (shiftIdx d a.val k)) := by
    intro k
    rw [D_ah_zero_apply, star_mul']
    calc
      (omega_d d ^ (b.val * (shiftIdx d a.val k).val) * ψ (shiftIdx d a.val k)) *
          (star (omega_d d ^ (b.val * (shiftIdx d a.val k).val)) * star (ψ (shiftIdx d a.val k)))
          = (omega_d d ^ (b.val * (shiftIdx d a.val k).val) *
              star (omega_d d ^ (b.val * (shiftIdx d a.val k).val))) *
            (ψ (shiftIdx d a.val k) * star (ψ (shiftIdx d a.val k))) := by ring
      _ = 1 * (ψ (shiftIdx d a.val k) * star (ψ (shiftIdx d a.val k))) := by
          rw [omega_d_mul_star]
      _ = ψ (shiftIdx d a.val k) * star (ψ (shiftIdx d a.val k)) := one_mul _
  simp_rw [hterm]
  exact (shiftEquiv d a.val).sum_comp (fun j => ψ j * star (ψ j))

lemma zmod_natCast_mod (d n : ℕ) :
    ((n % d : ℕ) : ZMod d) = (n : ZMod d) :=
  (ZMod.natCast_eq_natCast_iff' (n % d) n d).mpr (Nat.mod_mod n d)

lemma zmod_natCast_self (d : ℕ) :
    ((d : ℕ) : ZMod d) = 0 := by
  rw [← Nat.cast_zero]
  exact (ZMod.natCast_eq_natCast_iff' d 0 d).mpr (by simp)

lemma fin_sub_val_zmod (d : ℕ) (x y : Fin d) :
    ((x - y).val : ZMod d) = (x.val : ZMod d) - (y.val : ZMod d) := by
  have hy_neg : ((d - y.val : ℕ) : ZMod d) = -(y.val : ZMod d) := by
    have h : ((d - y.val : ℕ) : ZMod d) + (y.val : ZMod d) = 0 := by
      rw [← Nat.cast_add, Nat.sub_add_cancel y.isLt.le]
      exact zmod_natCast_self d
    exact eq_neg_of_add_eq_zero_left h
  rw [Fin.sub_def]
  dsimp
  rw [zmod_natCast_mod, Nat.cast_add, hy_neg]
  ring

lemma wh_inner_D_ah_shift (d : ℕ) [NeZero d] (a₁ b₁ a₂ b₂ : Fin d) (ψ : Fin d → ℂ) :
    ‖wh_inner d (D_ah d a₁ b₁ 0 ψ) (D_ah d a₂ b₂ 0 ψ)‖ =
      ‖wh_inner d ψ (D_ah d (a₂ - a₁) (b₂ - b₁) 0 ψ)‖ := by
  have hd : 1 ≤ d := NeZero.pos d
  let Δa : Fin d := a₂ - a₁
  let Δb : Fin d := b₂ - b₁
  let e1 := (shiftEquiv d a₁.val).symm
  have hshift : ∀ k' : Fin d,
      shiftIdx d a₂.val (e1 k') = shiftIdx d Δa.val k' := by
    intro k'
    ext
    dsimp [shiftIdx, e1, shiftEquiv]
    rw [Nat.mod_add_mod]
    apply (ZMod.natCast_eq_natCast_iff' _ _ d).mp
    simp only [Nat.cast_add, Nat.cast_mul]
    have hd1 : ((d - 1 : ℕ) : ZMod d) = -1 := by
      have h : ((d - 1 : ℕ) : ZMod d) + ((1 : ℕ) : ZMod d) = 0 := by
        rw [← Nat.cast_add, Nat.sub_add_cancel hd]
        exact zmod_natCast_self d
      rw [Nat.cast_one] at h
      exact eq_neg_of_add_eq_zero_left h
    have hΔ : (Δa.val : ZMod d) = (a₂.val : ZMod d) - (a₁.val : ZMod d) :=
      fin_sub_val_zmod d a₂ a₁
    rw [hd1, hΔ]
    ring
  let phase : ℂ := omega_d d ^ (b₁.val * (Δa.val * (d - 1)))
  have hphase_norm : ‖phase‖ = 1 := by
    dsimp [phase]; rw [norm_pow, omega_d_norm, one_pow]
  have hsum :
      phase * wh_inner d (D_ah d a₁ b₁ 0 ψ) (D_ah d a₂ b₂ 0 ψ) =
        wh_inner d ψ (D_ah d Δa Δb 0 ψ) := by
    unfold wh_inner
    rw [← (shiftEquiv d a₁.val).symm.sum_comp, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k' _
    have hD1 : D_ah d a₁ b₁ 0 ψ (e1 k') = omega_d d ^ (b₁.val * k'.val) * ψ k' := by
      rw [D_ah_zero_apply]
      have hkk : shiftIdx d a₁.val (e1 k') = k' := (shiftEquiv d a₁.val).apply_symm_apply k'
      rw [hkk]
    have hD2 : D_ah d a₂ b₂ 0 ψ (e1 k') =
        omega_d d ^ (b₂.val * (shiftIdx d Δa.val k').val) * ψ (shiftIdx d Δa.val k') := by
      rw [D_ah_zero_apply, hshift k']
    have hDΔ : D_ah d Δa Δb 0 ψ k' =
        omega_d d ^ (Δb.val * (shiftIdx d Δa.val k').val) * ψ (shiftIdx d Δa.val k') :=
      D_ah_zero_apply d Δa Δb ψ k'
    have hp1 : phase * omega_d d ^ (b₁.val * k'.val) =
        omega_d d ^ (b₁.val * (shiftIdx d Δa.val k').val) := by
      dsimp [phase]
      rw [← pow_add, ← mul_add, add_comm (Δa.val * (d - 1)) k'.val]
      apply omega_d_pow_eq_of_modEq
      exact (Nat.mod_modEq _ d).symm.mul_left b₁.val
    have hΔb : (Δb.val : ZMod d) = (b₂.val : ZMod d) - (b₁.val : ZMod d) :=
      fin_sub_val_zmod d b₂ b₁
    have hp2 : omega_d d ^ (b₂.val * (shiftIdx d Δa.val k').val) =
        omega_d d ^ (b₁.val * (shiftIdx d Δa.val k').val) *
        omega_d d ^ (Δb.val * (shiftIdx d Δa.val k').val) := by
      rw [← pow_add, ← add_mul]
      apply omega_d_pow_eq_of_modEq
      apply Nat.ModEq.mul_right
      apply (ZMod.natCast_eq_natCast_iff _ _ d).mp
      push_cast
      rw [hΔb]
      ring
    have hp2' : star (D_ah d a₂ b₂ 0 ψ (e1 k')) =
        star (omega_d d ^ (b₁.val * (shiftIdx d Δa.val k').val)) *
        star (D_ah d Δa Δb 0 ψ k') := by
      rw [hD2, hDΔ, hp2, mul_assoc, star_mul']
    rw [hD1, hp2']
    calc
      phase * (omega_d d ^ (b₁.val * k'.val) * ψ k' *
          (star (omega_d d ^ (b₁.val * (shiftIdx d Δa.val k').val)) *
            star (D_ah d Δa Δb 0 ψ k')))
          = (phase * omega_d d ^ (b₁.val * k'.val) *
              star (omega_d d ^ (b₁.val * (shiftIdx d Δa.val k').val))) *
            (ψ k' * star (D_ah d Δa Δb 0 ψ k')) := by ring
      _ = (omega_d d ^ (b₁.val * (shiftIdx d Δa.val k').val) *
            star (omega_d d ^ (b₁.val * (shiftIdx d Δa.val k').val))) *
          (ψ k' * star (D_ah d Δa Δb 0 ψ k')) := by rw [hp1]
      _ = 1 * (ψ k' * star (D_ah d Δa Δb 0 ψ k')) := by rw [omega_d_mul_star]
      _ = ψ k' * star (D_ah d Δa Δb 0 ψ k') := one_mul _
  have hnorm : ‖phase * wh_inner d (D_ah d a₁ b₁ 0 ψ) (D_ah d a₂ b₂ 0 ψ)‖ =
      ‖wh_inner d ψ (D_ah d Δa Δb 0 ψ)‖ := by rw [hsum]
  rw [norm_mul, hphase_norm, one_mul] at hnorm
  exact hnorm


/-- The open-quantum SIC family predicate, matching `OpenQuantumProblem23.HasSICPOVM`. -/
def HasSICFamilyViaWH (d : ℕ) : Prop :=
  ∃ Φ : Fin (d ^ 2) → EuclideanSpace ℂ (Fin d),
    (∀ i, ‖Φ i‖ = 1) ∧
    Pairwise fun i j =>
      Complex.normSq (∑ k : Fin d, star (Φ i k) * Φ j k) = ((d : ℝ) + 1)⁻¹

/-- Universal bridge: any Weyl–Heisenberg covariant `IsSICPOVM d ψ` yields an
    explicit `OpenQuantumProblem23` SIC-POVM frame in `EuclideanSpace ℂ (Fin d)`
    (`0 sorry`, `[propext, Classical.choice, Quot.sound]`). -/
theorem sicPOVM_Exists_to_hasSICFamilyViaWH (d : ℕ) [NeZero d]
    (h : SICPOVM_Exists d) : HasSICFamilyViaWH d := by
  rcases h with ⟨ψ, hψ⟩
  let idxEquiv : Fin (d ^ 2) ≃ Fin d × Fin d :=
    (Equiv.cast (congrArg Fin (sq d))).trans finProdFinEquiv.symm
  let Φ : Fin (d ^ 2) → EuclideanSpace ℂ (Fin d) := fun i =>
    let ab := idxEquiv i
    (WithLp.equiv 2 (Fin d → ℂ)).symm (D_ah d ab.1 ab.2 0 ψ)
  refine ⟨Φ, ?_, ?_⟩
  · intro i
    have hnormSq : wh_normSq d (D_ah d (idxEquiv i).1 (idxEquiv i).2 0 ψ) = 1 := by
      rw [wh_normSq_D_ah]
      exact hψ.norm_eq
    have hsq : ‖Φ i‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      rw [← hnormSq]
      unfold wh_normSq wh_inner
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      change ‖D_ah d (idxEquiv i).1 (idxEquiv i).2 0 ψ k‖ ^ 2 =
        (D_ah d (idxEquiv i).1 (idxEquiv i).2 0 ψ k *
          star (D_ah d (idxEquiv i).1 (idxEquiv i).2 0 ψ k)).re
      rw [show star (D_ah d (idxEquiv i).1 (idxEquiv i).2 0 ψ k) =
        starRingEnd ℂ (D_ah d (idxEquiv i).1 (idxEquiv i).2 0 ψ k) from rfl,
        Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg (Φ i)]
  · intro i j hij
    have hab_ne : idxEquiv i ≠ idxEquiv j := idxEquiv.injective.ne hij
    have hΔ_ne : ((idxEquiv j).1 - (idxEquiv i).1, (idxEquiv j).2 - (idxEquiv i).2) ≠ (0, 0) := by
      intro h0
      apply hab_ne
      have h1 : (idxEquiv j).1 - (idxEquiv i).1 = 0 := congrArg Prod.fst h0
      have h2 : (idxEquiv j).2 - (idxEquiv i).2 = 0 := congrArg Prod.snd h0
      exact Prod.ext (sub_eq_zero.mp h1).symm (sub_eq_zero.mp h2).symm
    have heq :
        Complex.normSq (∑ k : Fin d, star (Φ i k) * Φ j k) =
          ‖wh_inner d ψ (D_ah d ((idxEquiv j).1 - (idxEquiv i).1)
            ((idxEquiv j).2 - (idxEquiv i).2) 0 ψ)‖ ^ 2 := by
      have hstar_sum :
          (∑ k : Fin d, star (Φ i k) * Φ j k) =
            star (wh_inner d (D_ah d (idxEquiv i).1 (idxEquiv i).2 0 ψ)
              (D_ah d (idxEquiv j).1 (idxEquiv j).2 0 ψ)) := by
        unfold wh_inner
        rw [star_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        change star (D_ah d (idxEquiv i).1 (idxEquiv i).2 0 ψ k) *
            D_ah d (idxEquiv j).1 (idxEquiv j).2 0 ψ k =
          star (D_ah d (idxEquiv i).1 (idxEquiv i).2 0 ψ k *
            star (D_ah d (idxEquiv j).1 (idxEquiv j).2 0 ψ k))
        rw [star_mul', star_star, mul_comm]
      rw [hstar_sum, Complex.normSq_eq_norm_sq, norm_star, wh_inner_D_ah_shift]
    rw [heq]
    have h_equi := hψ.equiangular _ _ hΔ_ne
    have hpos : (d : ℝ) + 1 ≠ 0 := by positivity
    calc
      ‖wh_inner d ψ (D_ah d ((idxEquiv j).1 - (idxEquiv i).1) ((idxEquiv j).2 - (idxEquiv i).2) 0 ψ)‖ ^ 2
          = ((d : ℝ) + 1)⁻¹ * (((d : ℝ) + 1) *
              ‖wh_inner d ψ (D_ah d ((idxEquiv j).1 - (idxEquiv i).1)
                ((idxEquiv j).2 - (idxEquiv i).2) 0 ψ)‖ ^ 2) := by
            rw [← mul_assoc, inv_mul_cancel₀ hpos, one_mul]
      _ = ((d : ℝ) + 1)⁻¹ * 1 := by rw [h_equi]
      _ = ((d : ℝ) + 1)⁻¹ := mul_one _


end

end FormalConjecturesForMathlib.SICInformationTheory

end
