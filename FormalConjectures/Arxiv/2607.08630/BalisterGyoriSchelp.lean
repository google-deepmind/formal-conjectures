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
# The Balister–Győri–Schelp conjecture

*References:*
- [Perfect Matchings with Prescribed Differences Beyond Hall: The Two-Hole Problem](https://arxiv.org/abs/2607.08630)
  by *Aryeh Lev Zabokritskiy (Yohananov)* (2026)
- [Coloring vertices and edges of a graph by nonempty subsets of a set](https://doi.org/10.1016/j.ejc.2010.11.008)
  by *P. N. Balister, E. Győri, and R. H. Schelp*, European Journal of Combinatorics 32(4),
  533–537 (2011)
-/

namespace Arxiv.«2607.08630»

section BalisterGyoriSchelpHelpers

set_option linter.style.ams_attribute false
set_option linter.style.category_attribute false

namespace Part1


open scoped BigOperators

section SquarefreeRing

/-- The squarefree polynomial ring `ℚ[t₁, ..., t_M] / (t₁², ..., t_M²)`, represented by
its coefficients on subsets `S : Finset (Fin M)`. -/
@[ext]
structure SquarefreePoly (M : ℕ) where
  coeff : Finset (Fin M) → ℚ

namespace SquarefreePoly

variable {M : ℕ}

instance : Zero (SquarefreePoly M) := ⟨⟨fun _ => 0⟩⟩
instance : One (SquarefreePoly M) := ⟨⟨fun S => if S = ∅ then 1 else 0⟩⟩
instance : Add (SquarefreePoly M) := ⟨fun f g => ⟨fun S => f.coeff S + g.coeff S⟩⟩
instance : Neg (SquarefreePoly M) := ⟨fun f => ⟨fun S => -f.coeff S⟩⟩
instance : Sub (SquarefreePoly M) := ⟨fun f g => ⟨fun S => f.coeff S - g.coeff S⟩⟩
instance : SMul ℚ (SquarefreePoly M) := ⟨fun q f => ⟨fun S => q * f.coeff S⟩⟩
instance : Mul (SquarefreePoly M) :=
  ⟨fun f g => ⟨fun S => ∑ A ∈ S.powerset, f.coeff A * g.coeff (S \ A)⟩⟩

@[local simp] lemma zero_coeff (S : Finset (Fin M)) : (0 : SquarefreePoly M).coeff S = 0 := rfl
@[local simp] lemma one_coeff (S : Finset (Fin M)) :
    (1 : SquarefreePoly M).coeff S = if S = ∅ then 1 else 0 := rfl
@[local simp] lemma add_coeff (f g : SquarefreePoly M) (S : Finset (Fin M)) :
    (f + g).coeff S = f.coeff S + g.coeff S := rfl
@[local simp] lemma neg_coeff (f : SquarefreePoly M) (S : Finset (Fin M)) :
    (-f).coeff S = -f.coeff S := rfl
@[local simp] lemma sub_coeff (f g : SquarefreePoly M) (S : Finset (Fin M)) :
    (f - g).coeff S = f.coeff S - g.coeff S := rfl
@[local simp] lemma smul_coeff (q : ℚ) (f : SquarefreePoly M) (S : Finset (Fin M)) :
    (q • f).coeff S = q * f.coeff S := rfl
lemma mul_coeff (f g : SquarefreePoly M) (S : Finset (Fin M)) :
    (f * g).coeff S = ∑ A ∈ S.powerset, f.coeff A * g.coeff (S \ A) := rfl

private lemma mul_comm_aux (f g : SquarefreePoly M) (S : Finset (Fin M)) :
    (f * g).coeff S = (g * f).coeff S := by
  simp only [mul_coeff]
  refine Finset.sum_bij (fun A _ => S \ A) ?_ ?_ ?_ ?_
  · intro A hA
    exact Finset.mem_powerset.mpr Finset.sdiff_subset
  · intro A₁ hA₁ A₂ hA₂ h
    have h1 := Finset.mem_powerset.mp hA₁
    have h2 := Finset.mem_powerset.mp hA₂
    rw [← Finset.sdiff_sdiff_eq_self h1, ← Finset.sdiff_sdiff_eq_self h2, h]
  · intro B hB
    refine ⟨S \ B, Finset.mem_powerset.mpr Finset.sdiff_subset, ?_⟩
    exact Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hB)
  · intro A hA
    have h1 := Finset.mem_powerset.mp hA
    rw [Finset.sdiff_sdiff_eq_self h1, mul_comm]

private lemma mul_assoc_aux (f g h : SquarefreePoly M) (S : Finset (Fin M)) :
    ((f * g) * h).coeff S = (f * (g * h)).coeff S := by
  simp only [mul_coeff, Finset.sum_mul, Finset.mul_sum]
  simp_rw [← mul_assoc]
  rw [Finset.sum_sigma' (s := S.powerset) (t := fun x => x.powerset)
    (f := fun x i => f.coeff i * g.coeff (x \ i) * h.coeff (S \ x))]
  rw [Finset.sum_sigma' (s := S.powerset) (t := fun x => (S \ x).powerset)
    (f := fun x i => f.coeff x * g.coeff i * h.coeff ((S \ x) \ i))]
  refine Finset.sum_bij (fun p _ => Sigma.mk p.2 (p.1 \ p.2)) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_powerset] at hp ⊢
    exact ⟨hp.2.trans hp.1, Finset.sdiff_subset_sdiff hp.1 Finset.Subset.rfl⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.mem_sigma, Finset.mem_powerset] at hp₁ hp₂
    have hA : p₁.2 = p₂.2 := congrArg Sigma.fst heq
    have hC : p₁.1 \ p₁.2 = p₂.1 \ p₂.2 := congrArg Sigma.snd heq
    have hB : p₁.1 = p₂.1 := by
      rw [← Finset.sdiff_union_of_subset hp₁.2,
        ← Finset.sdiff_union_of_subset hp₂.2, hC, hA]
    exact Sigma.ext hB (heq_of_eq hA)
  · intro q hq
    simp only [Finset.mem_sigma, Finset.mem_powerset] at hq
    refine ⟨Sigma.mk (q.1 ∪ q.2) q.1, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_powerset]
      exact ⟨Finset.union_subset hq.1 (hq.2.trans Finset.sdiff_subset),
        Finset.subset_union_left⟩
    · have hdisj : Disjoint q.1 q.2 :=
        Finset.disjoint_left.mpr fun _ hx hxs => (Finset.mem_sdiff.mp (hq.2 hxs)).2 hx
      simp only [Finset.union_sdiff_cancel_left hdisj]
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_powerset] at hp
    have hsub : S \ p.1 = (S \ p.2) \ (p.1 \ p.2) := by
      ext x
      simp only [Finset.mem_sdiff]
      constructor
      · intro ⟨hxS, hxp1⟩
        exact ⟨⟨hxS, fun h => hxp1 (hp.2 h)⟩, fun h => hxp1 h.1⟩
      · intro ⟨⟨hxS, hxp2⟩, hx⟩
        refine ⟨hxS, fun h => hx ⟨h, hxp2⟩⟩
    rw [← hsub]

instance : CommRing (SquarefreePoly M) where
  add_assoc a b c := by ext S; simp [add_assoc]
  zero_add a := by ext S; simp
  add_zero a := by ext S; simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext S; simp
  sub_eq_add_neg a b := by ext S; simp [sub_eq_add_neg]
  add_comm a b := by ext S; simp [add_comm]
  left_distrib a b c := by
    ext S; simp [mul_coeff, mul_add, Finset.sum_add_distrib]
  right_distrib a b c := by
    ext S; simp [mul_coeff, add_mul, Finset.sum_add_distrib]
  zero_mul a := by ext S; simp [mul_coeff]
  mul_zero a := by ext S; simp [mul_coeff]
  mul_assoc a b c := by ext S; exact mul_assoc_aux a b c S
  one_mul a := by
    ext S
    rw [mul_coeff, Finset.sum_eq_single ∅]
    · simp
    · intro A _ hA; simp [hA]
    · intro h; exact absurd (Finset.mem_powerset.mpr (Finset.empty_subset S)) h
  mul_one a := by
    ext S
    rw [mul_comm_aux, mul_coeff, Finset.sum_eq_single ∅]
    · simp
    · intro A _ hA; simp [hA]
    · intro h; exact absurd (Finset.mem_powerset.mpr (Finset.empty_subset S)) h
  mul_comm a b := by ext S; exact mul_comm_aux a b S

instance : Algebra ℚ (SquarefreePoly M) where
  algebraMap :=
    { toFun := fun q => ⟨fun S => if S = ∅ then q else 0⟩
      map_one' := by ext S; simp
      map_mul' := fun x y => by
        ext S
        rw [mul_coeff, Finset.sum_eq_single ∅]
        · by_cases hS : S = ∅ <;> simp [hS]
        · intro A _ hA; simp [hA]
        · intro h; exact absurd (Finset.mem_powerset.mpr (Finset.empty_subset S)) h
      map_zero' := by ext S; simp
      map_add' := fun x y => by ext S; by_cases hS : S = ∅ <;> simp [hS] }
  commutes' x f := mul_comm _ _
  smul_def' q f := by
    ext S
    rw [smul_coeff, mul_coeff, Finset.sum_eq_single ∅]
    · simp
    · intro A _ hA; simp [hA]
    · intro h; exact absurd (Finset.mem_powerset.mpr (Finset.empty_subset S)) h

@[local simp] lemma algebraMap_coeff (q : ℚ) (S : Finset (Fin M)) :
    (algebraMap ℚ (SquarefreePoly M) q).coeff S = if S = ∅ then q else 0 := rfl

/-- The indeterminate `t i` in `SquarefreePoly M`. -/
def t (i : Fin M) : SquarefreePoly M :=
  ⟨fun S => if S = {i} then 1 else 0⟩

@[local simp] lemma t_coeff (i : Fin M) (S : Finset (Fin M)) :
    (t i).coeff S = if S = {i} then 1 else 0 := rfl

/-- Constant-term evaluation `f ↦ f.coeff ∅`, a ring hom `SquarefreePoly M →+* ℚ`. -/
def evalZero : SquarefreePoly M →+* ℚ where
  toFun f := f.coeff ∅
  map_one' := by simp
  map_mul' f g := by simp [mul_coeff]
  map_zero' := by simp
  map_add' f g := by simp

@[local simp] lemma evalZero_apply (f : SquarefreePoly M) : evalZero f = f.coeff ∅ := rfl
@[local simp] lemma evalZero_t (i : Fin M) : evalZero (t i : SquarefreePoly M) = 0 := by
  simp [evalZero, t]

@[local simp] lemma finset_sum_coeff {ι : Type*} (s : Finset ι) (f : ι → SquarefreePoly M)
    (S : Finset (Fin M)) : (∑ i ∈ s, f i).coeff S = ∑ i ∈ s, (f i).coeff S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

lemma pow_coeff_eq_zero_of_card_lt {g : SquarefreePoly M} (hg : g.coeff ∅ = 0) :
    ∀ k (S : Finset (Fin M)), S.card < k → (g ^ k).coeff S = 0
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | k + 1, S, h => by
    rw [pow_succ', mul_coeff]
    refine Finset.sum_eq_zero fun A hA => ?_
    by_cases hAe : A = ∅
    · simp [hAe, hg]
    · have hAsub : A ⊆ S := Finset.mem_powerset.mp hA
      have hAne : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr hAe
      have hcard : (S \ A).card < k := by
        have := Finset.card_sdiff_add_card_eq_card hAsub
        have hpos : 0 < A.card := Finset.card_pos.mpr hAne
        omega
      rw [pow_coeff_eq_zero_of_card_lt hg k (S \ A) hcard, mul_zero]

/-- Elements of the maximal ideal `m = {g | g.coeff ∅ = 0}` are nilpotent of index `M + 1`. -/
theorem pow_succ_eq_zero_of_evalZero_eq_zero {g : SquarefreePoly M} (hg : g.coeff ∅ = 0) :
    g ^ (M + 1) = 0 := by
  ext S
  refine pow_coeff_eq_zero_of_card_lt hg (M + 1) S ?_
  have hle : S.card ≤ M := by
    calc S.card ≤ (Finset.univ : Finset (Fin M)).card := Finset.card_le_univ S
      _ = M := Fintype.card_fin M
  omega

/-- Truncated logarithm `log(1 + g) = ∑_{m=1}^M (-1)^{m-1}/m * g^m`. -/
noncomputable def log1p (g : SquarefreePoly M) : SquarefreePoly M :=
  ∑ m ∈ Finset.Icc 1 M, (((-1 : ℚ) ^ (m - 1) / m) • g ^ m)

/-- Truncated exponential `exp(g) = ∑_{m=0}^M g^m / m!`. -/
noncomputable def exp (g : SquarefreePoly M) : SquarefreePoly M :=
  ∑ m ∈ Finset.range (M + 1), (((m.factorial : ℚ)⁻¹) • g ^ m)

lemma log1p_coeff_empty (g : SquarefreePoly M) (hg : g.coeff ∅ = 0) :
    (log1p g).coeff ∅ = 0 := by
  simp only [log1p, finset_sum_coeff, smul_coeff]
  refine Finset.sum_eq_zero fun m hm => ?_
  have hm0 : m ≠ 0 := by have := (Finset.mem_Icc.mp hm).1; omega
  rw [← evalZero_apply, map_pow, evalZero_apply, hg, zero_pow hm0, mul_zero]

lemma exp_coeff_empty (g : SquarefreePoly M) (hg : g.coeff ∅ = 0) :
    (exp g).coeff ∅ = 1 := by
  simp only [exp, finset_sum_coeff, smul_coeff]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro m _ hm
    rw [← evalZero_apply, map_pow, evalZero_apply, hg, zero_pow hm, mul_zero]
  · simp

lemma mul_pow_eq_zero_of_evalZero_eq_zero {a b : SquarefreePoly M}
    (ha : a.coeff ∅ = 0) (hb : b.coeff ∅ = 0) {i j : ℕ} (hij : M < i + j) :
    a ^ i * b ^ j = 0 := by
  ext S
  rw [mul_coeff]
  refine Finset.sum_eq_zero fun A hA => ?_
  have hAsub : A ⊆ S := Finset.mem_powerset.mp hA
  have hsum : A.card + (S \ A).card = S.card := by
    rw [add_comm, Finset.card_sdiff_add_card_eq_card hAsub]
  have hS : S.card ≤ M := by
    calc S.card ≤ (Finset.univ : Finset (Fin M)).card := Finset.card_le_univ S
      _ = M := Fintype.card_fin M
  by_cases hi : A.card < i
  · rw [pow_coeff_eq_zero_of_card_lt ha i A hi, zero_mul]
  · have hj : (S \ A).card < j := by omega
    rw [pow_coeff_eq_zero_of_card_lt hb j (S \ A) hj, mul_zero]

/-- `exp(a + b) = exp(a) * exp(b)` for `a, b ∈ m`. -/
theorem exp_add {a b : SquarefreePoly M} (ha : a.coeff ∅ = 0) (hb : b.coeff ∅ = 0) :
    exp (a + b) = exp a * exp b := by
  simp only [exp]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum, smul_mul_smul_comm]
  have hsplit : ∀ m ∈ Finset.range (M + 1),
      ((m.factorial : ℚ)⁻¹ • (a + b) ^ m) =
        ∑ i ∈ Finset.range (m + 1),
          ((i.factorial : ℚ)⁻¹ * ((m - i).factorial : ℚ)⁻¹) •
            (a ^ i * b ^ (m - i)) := by
    intro m _
    rw [add_pow, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hchoose : (m.choose i : ℚ) * (m.factorial : ℚ)⁻¹ =
        (i.factorial : ℚ)⁻¹ * ((m - i).factorial : ℚ)⁻¹ := by
      have hm : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have h1 : (i.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
      have h2 : ((m - i).factorial : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - i))
      have hnat : i.factorial * (m - i).factorial * m.choose i = m.factorial := by
        have := Nat.choose_mul_factorial_mul_factorial him
        linarith
      have hq : (i.factorial : ℚ) * ((m - i).factorial : ℚ) * (m.choose i : ℚ) =
          (m.factorial : ℚ) := by exact_mod_cast hnat
      field_simp [hm, h1, h2]
      linarith
    rw [mul_comm (a ^ i * b ^ (m - i)), ← nsmul_eq_mul,
      ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, mul_comm (m.factorial : ℚ)⁻¹, hchoose]
  have hL :
      (∑ m ∈ Finset.range (M + 1), ∑ i ∈ Finset.range (m + 1),
          ((i.factorial : ℚ)⁻¹ * ((m - i).factorial : ℚ)⁻¹) • (a ^ i * b ^ (m - i))) =
        ∑ p ∈ (Finset.range (M + 1)).sigma (fun m => Finset.range (m + 1)),
          ((p.2.factorial : ℚ)⁻¹ * ((p.1 - p.2).factorial : ℚ)⁻¹) •
            (a ^ p.2 * b ^ (p.1 - p.2)) := by
    rw [Finset.sum_sigma']
  rw [Finset.sum_congr rfl hsplit, hL]
  have hzero : ∀ i ∈ Finset.range (M + 1), ∀ j ∈ Finset.range (M + 1), M < i + j →
      ((i.factorial : ℚ)⁻¹ * (j.factorial : ℚ)⁻¹) • (a ^ i * b ^ j) = 0 := by
    intro i _ j _ hij
    rw [mul_pow_eq_zero_of_evalZero_eq_zero ha hb hij, smul_zero]
  rw [Finset.sum_sigma' (Finset.range (M + 1)) (fun _ => Finset.range (M + 1))]
  refine Finset.sum_bij_ne_zero (fun p _ _ => Sigma.mk p.2 (p.1 - p.2)) ?_ ?_ ?_ ?_
  · intro p hp _
    simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
    omega
  · intro p₁ hp₁ _ p₂ hp₂ _ heq
    simp only [Finset.mem_sigma, Finset.mem_range] at hp₁ hp₂
    have h1 : p₁.2 = p₂.2 := congrArg Sigma.fst heq
    have h2 : p₁.1 - p₁.2 = p₂.1 - p₂.2 := congrArg Sigma.snd heq
    have hfst : p₁.1 = p₂.1 := by omega
    exact Sigma.ext hfst (heq_of_eq h1)
  · intro q hq hq0
    simp only [Finset.mem_sigma, Finset.mem_range] at hq
    have hle : q.1 + q.2 < M + 1 := by
      by_contra hlt
      exact hq0 (hzero q.1 (Finset.mem_range.mpr hq.1) q.2 (Finset.mem_range.mpr hq.2) (by omega))
    refine ⟨Sigma.mk (q.1 + q.2) q.1, ?_, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_range]
      exact ⟨hle, Nat.lt_succ_of_le (Nat.le_add_right q.1 q.2)⟩
    · simpa [Nat.add_sub_cancel_left] using hq0
    · exact Sigma.ext rfl (heq_of_eq (Nat.add_sub_cancel_left q.1 q.2))
  · intro p _ _; rfl

section PolyNilp

open Polynomial

private lemma poly_pow_coeff_zero {p : (SquarefreePoly M)[X]}
    (hp : ∀ n, (p.coeff n).coeff ∅ = 0) :
    ∀ k n (S : Finset (Fin M)), S.card < k → ((p ^ k).coeff n).coeff S = 0
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | k + 1, n, S, h => by
    rw [pow_succ', coeff_mul, finset_sum_coeff]
    refine Finset.sum_eq_zero fun ij _ => ?_
    rw [mul_coeff]
    refine Finset.sum_eq_zero fun A hA => ?_
    by_cases hAe : A = ∅
    · simp [hAe, hp ij.1]
    · have hAsub : A ⊆ S := Finset.mem_powerset.mp hA
      have hAne : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr hAe
      have hcard : (S \ A).card < k := by
        have := Finset.card_sdiff_add_card_eq_card hAsub
        have hpos : 0 < A.card := Finset.card_pos.mpr hAne
        omega
      rw [poly_pow_coeff_zero hp k ij.2 (S \ A) hcard, mul_zero]

lemma poly_pow_succ_eq_zero {p : (SquarefreePoly M)[X]}
    (hp : ∀ n, (p.coeff n).coeff ∅ = 0) : p ^ (M + 1) = 0 := by
  ext n S
  refine poly_pow_coeff_zero hp (M + 1) n S ?_
  have hle : S.card ≤ M := by
    calc S.card ≤ (Finset.univ : Finset (Fin M)).card := Finset.card_le_univ S
      _ = M := Fintype.card_fin M
  omega

lemma poly_mul_pow_eq_zero {p q : (SquarefreePoly M)[X]}
    (hp : ∀ n, (p.coeff n).coeff ∅ = 0) (hq : ∀ n, (q.coeff n).coeff ∅ = 0) :
    p ^ M * q = 0 := by
  ext n S
  rw [coeff_mul, finset_sum_coeff]
  refine Finset.sum_eq_zero fun ij _ => ?_
  rw [mul_coeff]
  refine Finset.sum_eq_zero fun A hA => ?_
  have hAsub : A ⊆ S := Finset.mem_powerset.mp hA
  have hS : S.card ≤ M := by
    calc S.card ≤ (Finset.univ : Finset (Fin M)).card := Finset.card_le_univ S
      _ = M := Fintype.card_fin M
  by_cases hAcard : A.card < M
  · rw [poly_pow_coeff_zero hp M ij.1 A hAcard, zero_mul]
  · have hAeq : A = S := Finset.eq_of_subset_of_card_le hAsub (by omega)
    simp [hAeq, hq ij.2]

private lemma derivative_nilp {p : (SquarefreePoly M)[X]}
    (hp : ∀ n, (p.coeff n).coeff ∅ = 0) :
    ∀ n, ((derivative p).coeff n).coeff ∅ = 0 := by
  intro n
  rw [coeff_derivative, ← evalZero_apply, map_mul, evalZero_apply, hp (n + 1), zero_mul]

noncomputable def log1pPoly (p : (SquarefreePoly M)[X]) : (SquarefreePoly M)[X] :=
  ∑ m ∈ Finset.Icc 1 M, (((-1 : ℚ) ^ (m - 1) / m) • p ^ m)

private noncomputable def expPoly (p : (SquarefreePoly M)[X]) : (SquarefreePoly M)[X] :=
  ∑ m ∈ Finset.range (M + 1), (((m.factorial : ℚ)⁻¹) • p ^ m)

noncomputable def inv1pPoly (p : (SquarefreePoly M)[X]) : (SquarefreePoly M)[X] :=
  ∑ k ∈ Finset.range (M + 1), (-p) ^ k

lemma one_add_mul_inv1pPoly {p : (SquarefreePoly M)[X]}
    (hp : ∀ n, (p.coeff n).coeff ∅ = 0) : (1 + p) * inv1pPoly p = 1 := by
  rw [inv1pPoly]
  have h := geom_sum_mul (-p) (M + 1)
  have hpow : (-p) ^ (M + 1) = 0 := by
    rw [neg_pow, poly_pow_succ_eq_zero hp, mul_zero]
  rw [hpow, zero_sub] at h
  linear_combination -h

private lemma derivative_inv1pPoly {p : (SquarefreePoly M)[X]}
    (hp : ∀ n, (p.coeff n).coeff ∅ = 0) :
    derivative (inv1pPoly p) = -(inv1pPoly p ^ 2 * derivative p) := by
  have h := congrArg derivative (one_add_mul_inv1pPoly hp)
  rw [derivative_mul, derivative_one, derivative_add, derivative_one, zero_add] at h
  have h2 := congrArg (inv1pPoly p * ·) h
  simp only [mul_zero, mul_add] at h2
  have hmul : inv1pPoly p * ((1 + p) * derivative (inv1pPoly p)) = derivative (inv1pPoly p) := by
    rw [← mul_assoc, mul_comm (inv1pPoly p) (1 + p), one_add_mul_inv1pPoly hp, one_mul]
  rw [hmul] at h2
  linear_combination h2

lemma derivative_log1pPoly {p : (SquarefreePoly M)[X]}
    (hp : ∀ n, (p.coeff n).coeff ∅ = 0) :
    derivative (log1pPoly p) = inv1pPoly p * derivative p := by
  rw [log1pPoly, map_sum]
  have hterm : ∀ m ∈ Finset.Icc 1 M,
      derivative ((((-1 : ℚ) ^ (m - 1) / m) • p ^ m)) =
        (-p) ^ (m - 1) * derivative p := by
    intro m hm
    have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hm).1; omega)
    rw [derivative_smul, derivative_pow, mul_assoc, map_natCast, ← nsmul_eq_mul,
      ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
    have hcoef : ((-1 : ℚ) ^ (m - 1) / m) * (m : ℚ) = (-1 : ℚ) ^ (m - 1) := by
      field_simp [hm0]
    rw [hcoef, Algebra.smul_def, map_pow, map_neg, map_one, ← mul_assoc, ← neg_pow]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
  have hsum : ∑ m ∈ Finset.Icc 1 M, (-p) ^ (m - 1) =
      ∑ k ∈ Finset.range M, (-p) ^ k := by
    refine Finset.sum_bij (fun m _ => m - 1) ?_ ?_ ?_ ?_
    · intro m hm; rw [Finset.mem_range]; have := Finset.mem_Icc.mp hm; omega
    · intro m₁ hm₁ m₂ hm₂ h
      have := (Finset.mem_Icc.mp hm₁).1
      have := (Finset.mem_Icc.mp hm₂).1
      omega
    · intro k hk
      refine ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega,
        by have := Finset.mem_range.mp hk; omega⟩, rfl⟩
    · intro _ _; rfl
  rw [hsum, inv1pPoly, Finset.sum_range_succ, add_mul]
  have hzero : (-p) ^ M * derivative p = 0 := by
    rw [neg_pow, mul_assoc, poly_mul_pow_eq_zero hp (derivative_nilp hp), mul_zero]
  rw [hzero, add_zero]

private lemma derivative_expPoly {p : (SquarefreePoly M)[X]}
    (hp : ∀ n, (p.coeff n).coeff ∅ = 0) :
    derivative (expPoly p) = expPoly p * derivative p := by
  conv_lhs => rw [expPoly, map_sum, Finset.sum_range_succ', pow_zero, derivative_smul,
    derivative_one, smul_zero, add_zero]
  have hterm : ∀ m ∈ Finset.range M,
      derivative ((((m + 1).factorial : ℚ)⁻¹) • p ^ (m + 1)) =
        (((m.factorial : ℚ)⁻¹) • p ^ m) * derivative p := by
    intro m _
    rw [derivative_smul, derivative_pow, mul_assoc, map_natCast, ← nsmul_eq_mul,
      ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
    have hm1 : ((m + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    have hfac :
        (((m + 1).factorial : ℚ)⁻¹) * ((m + 1 : ℕ) : ℚ) = (m.factorial : ℚ)⁻¹ := by
      rw [Nat.factorial_succ, Nat.cast_mul]
      have hf : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      field_simp [hm1, hf]
    rw [hfac, Nat.add_sub_cancel, smul_mul_assoc]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
  conv_rhs => rw [expPoly, Finset.sum_range_succ, add_mul]
  have hzero : (((M.factorial : ℚ)⁻¹) • p ^ M) * derivative p = 0 := by
    rw [smul_mul_assoc, poly_mul_pow_eq_zero hp (derivative_nilp hp), smul_zero]
  rw [hzero, add_zero]

private lemma log1pPoly_nilp {p : (SquarefreePoly M)[X]}
    (hp : ∀ n, (p.coeff n).coeff ∅ = 0) :
    ∀ n, ((log1pPoly p).coeff n).coeff ∅ = 0 := by
  intro n
  rw [log1pPoly, finsetSum_coeff, finset_sum_coeff]
  refine Finset.sum_eq_zero fun m hm => ?_
  rw [coeff_smul, smul_coeff]
  have hm0 : m ≠ 0 := by have := (Finset.mem_Icc.mp hm).1; omega
  have h0 : ((p ^ m).coeff n).coeff ∅ = 0 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
    exact poly_pow_coeff_zero hp (k + 1) n ∅ (by simp)
  rw [h0, mul_zero]

private lemma expPoly_sub_one_nilp {p : (SquarefreePoly M)[X]}
    (hp : ∀ n, (p.coeff n).coeff ∅ = 0) :
    ∀ n, ((expPoly p - 1).coeff n).coeff ∅ = 0 := by
  intro n
  rw [coeff_sub, sub_coeff, expPoly, finsetSum_coeff, Finset.sum_range_succ',
    pow_zero, coeff_smul, coeff_one]
  have hrest :
      (∑ x ∈ Finset.range M,
        (((x + 1).factorial : ℚ)⁻¹ • p ^ (x + 1)).coeff n).coeff ∅ = 0 := by
    rw [finset_sum_coeff]
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [coeff_smul, smul_coeff, poly_pow_coeff_zero hp (x + 1) n ∅ (by simp), mul_zero]
  rw [add_coeff, hrest, zero_add, smul_coeff]
  by_cases hn : n = 0 <;> simp [hn]

lemma eq_C_of_derivative_eq_zero_rat {q : (SquarefreePoly M)[X]}
    (hq : derivative q = 0) : q = C (q.coeff 0) := by
  ext n S
  rw [coeff_C]
  by_cases hn : n = 0
  · simp [hn]
  · simp only [hn, ↓reduceIte, zero_coeff]
    have hq' := congrArg (fun f => (f.coeff (n - 1)).coeff S) hq
    simp only [coeff_derivative, coeff_zero, zero_coeff] at hq'
    have hnat : n - 1 + 1 = n := Nat.sub_add_cancel (Nat.pos_of_ne_zero hn)
    have hmul : (q.coeff (n - 1 + 1) * ((n - 1 : ℕ) + 1 : SquarefreePoly M)).coeff S =
        (n : ℚ) * (q.coeff n).coeff S := by
      rw [← Nat.cast_succ, hnat, mul_comm, ← nsmul_eq_mul,
        ← Nat.cast_smul_eq_nsmul ℚ, smul_coeff, Nat.succ_eq_add_one, hnat]
    rw [hmul] at hq'
    have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    exact (mul_eq_zero.mp hq').resolve_left hn0

lemma eval_zero_log1pPoly {p : (SquarefreePoly M)[X]} (hp0 : p.eval 0 = 0) :
    (log1pPoly p).eval 0 = 0 := by
  rw [log1pPoly, eval_finsetSum]
  refine Finset.sum_eq_zero fun m hm => ?_
  have hm0 : m ≠ 0 := by have := (Finset.mem_Icc.mp hm).1; omega
  simp [eval_smul, eval_pow, hp0, zero_pow hm0]

private lemma eval_zero_expPoly {p : (SquarefreePoly M)[X]} (hp0 : p.eval 0 = 0) :
    (expPoly p).eval 0 = 1 := by
  rw [expPoly, eval_finsetSum, Finset.sum_eq_single 0]
  · simp
  · intro m _ hm; simp [eval_smul, eval_pow, hp0, zero_pow hm]
  · simp

private lemma eval_one_log1pPoly (g : SquarefreePoly M) :
    (log1pPoly (C g * X)).eval 1 = log1p g := by
  simp [log1pPoly, log1p, eval_finsetSum, eval_smul, eval_pow]

private lemma eval_one_expPoly (g : SquarefreePoly M) :
    (expPoly (C g * X)).eval 1 = exp g := by
  simp [expPoly, exp, eval_finsetSum, eval_smul, eval_pow]

/-- `exp (log1p g) = 1 + g` for `g ∈ m`. -/
theorem exp_log1p {g : SquarefreePoly M} (hg : g.coeff ∅ = 0) : exp (log1p g) = 1 + g := by
  let p : (SquarefreePoly M)[X] := C g * X
  have hp : ∀ n, (p.coeff n).coeff ∅ = 0 := fun n => by
    simp only [p, coeff_C_mul]
    rw [← evalZero_apply, map_mul, evalZero_apply, hg, zero_mul]
  let q := expPoly (log1pPoly p) * inv1pPoly p
  have hderiv : derivative q = 0 := by
    simp only [q, derivative_mul, derivative_expPoly (log1pPoly_nilp hp),
      derivative_log1pPoly hp, derivative_inv1pPoly hp]
    ring
  have hC := eq_C_of_derivative_eq_zero_rat hderiv
  have hp0 : p.eval 0 = 0 := by simp [p]
  have h0 : q.eval 0 = 1 := by
    simp only [q, eval_mul, inv1pPoly, eval_zero_expPoly (eval_zero_log1pPoly hp0), eval_finsetSum,
      eval_pow, eval_neg]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro b _ hb; simp [hp0, zero_pow hb]
    · simp
  have hq0 : q.coeff 0 = 1 := by
    have := congrArg (eval 0) hC
    rw [h0, eval_C] at this
    exact this.symm
  have hq1 : q = 1 := by rw [hC, hq0, map_one]
  have hmul : expPoly (log1pPoly p) = 1 + p := by
    calc expPoly (log1pPoly p) = q * (1 + p) := by
          simp only [q, mul_assoc, mul_comm (inv1pPoly p) (1 + p), one_add_mul_inv1pPoly hp,
            mul_one]
      _ = 1 + p := by rw [hq1, one_mul]
  have hev := congrArg (eval 1) hmul
  simp only [eval_add, eval_one, eval_mul, eval_C, eval_X, mul_one, p] at hev
  have hev' : (expPoly (log1pPoly (C g * X))).eval 1 = exp (log1p g) := by
    simp only [expPoly, exp, eval_finsetSum, eval_smul, eval_pow, eval_one_log1pPoly]
  rw [hev'] at hev
  exact hev

/-- `log1p (exp g - 1) = g` for `g ∈ m`. -/
theorem log1p_exp {g : SquarefreePoly M} (hg : g.coeff ∅ = 0) : log1p (exp g - 1) = g := by
  let p : (SquarefreePoly M)[X] := C g * X
  have hp : ∀ n, (p.coeff n).coeff ∅ = 0 := fun n => by
    simp only [p, coeff_C_mul]
    rw [← evalZero_apply, map_mul, evalZero_apply, hg, zero_mul]
  let h := expPoly p - 1
  have hh : ∀ n, (h.coeff n).coeff ∅ = 0 := expPoly_sub_one_nilp hp
  have hderiv : derivative (log1pPoly h - p) = 0 := by
    rw [derivative_sub, derivative_log1pPoly hh]
    have hdh : derivative h = expPoly p * derivative p := by
      simp [h, derivative_expPoly hp]
    rw [hdh, ← mul_assoc]
    have h1h : inv1pPoly h * expPoly p = 1 := by
      have : expPoly p = 1 + h := by simp [h]
      rw [this, mul_comm, one_add_mul_inv1pPoly hh]
    rw [h1h, one_mul, sub_self]
  have hC := eq_C_of_derivative_eq_zero_rat hderiv
  have hp0 : p.eval 0 = 0 := by simp [p]
  have hh0 : h.eval 0 = 0 := by simp [h, eval_zero_expPoly hp0]
  have h0 : (log1pPoly h - p).eval 0 = 0 := by
    simp [eval_zero_log1pPoly hh0, hp0]
  have hq0 : (log1pPoly h - p).coeff 0 = 0 := by
    have := congrArg (eval 0) hC
    rw [h0, eval_C] at this
    exact this.symm
  have hsub : log1pPoly h = p := sub_eq_zero.mp (by rw [hC, hq0, map_zero])
  have hev := congrArg (eval 1) hsub
  have hev_h : (log1pPoly h).eval 1 = log1p (exp g - 1) := by
    simp only [log1pPoly, log1p, eval_finsetSum, eval_smul, eval_pow, h, eval_sub, eval_one]
    rw [eval_one_expPoly g]
  rw [hev_h] at hev
  simpa [p] using hev

end PolyNilp

/-- `log1p (g + h + g * h) = log1p g + log1p h` for `g, h ∈ m`. -/
theorem log1p_mul {g h : SquarefreePoly M} (hg : g.coeff ∅ = 0) (hh : h.coeff ∅ = 0) :
    log1p (g + h + g * h) = log1p g + log1p h := by
  have hlg : (log1p g).coeff ∅ = 0 := log1p_coeff_empty g hg
  have hlh : (log1p h).coeff ∅ = 0 := log1p_coeff_empty h hh
  have hexp : exp (log1p g + log1p h) = 1 + (g + h + g * h) := by
    rw [exp_add hlg hlh, exp_log1p hg, exp_log1p hh]
    ring
  have := congrArg (fun x => log1p (x - 1)) hexp
  rw [log1p_exp (by simp [hlg, hlh]), add_sub_cancel_left] at this
  exact this.symm

section Partitions

private lemma pow_coeff_eq_sum_ordered (L : SquarefreePoly M) :
    ∀ m (S : Finset (Fin M)),
      (L ^ m).coeff S =
        ∑ f : Fin m → Finset (Fin M),
          if (∀ i j, i ≠ j → Disjoint (f i) (f j)) ∧ Finset.univ.sup f = S
          then ∏ i, L.coeff (f i) else 0
  | 0, S => by
    rw [pow_zero, one_coeff]
    simp [eq_comm]
  | m + 1, S => by
    rw [pow_succ, mul_coeff]
    simp_rw [pow_coeff_eq_sum_ordered L m, Finset.sum_mul, ite_mul, zero_mul]
    have hsig :
        (∑ x ∈ S.powerset, ∑ f : Fin m → Finset (Fin M),
            if (∀ i j, i ≠ j → Disjoint (f i) (f j)) ∧ Finset.univ.sup f = x
            then (∏ i, L.coeff (f i)) * L.coeff (S \ x) else 0) =
          ∑ p ∈ S.powerset.sigma
              (fun _ => (Finset.univ : Finset (Fin m → Finset (Fin M)))),
            if (∀ i j, i ≠ j → Disjoint (p.2 i) (p.2 j)) ∧ Finset.univ.sup p.2 = p.1
            then (∏ i, L.coeff (p.2 i)) * L.coeff (S \ p.1) else 0 := by
      rw [Finset.sum_sigma']
    rw [hsig]
    refine Finset.sum_bij_ne_zero (fun p _ _ => Fin.snoc p.2 (S \ p.1)) ?_ ?_ ?_ ?_
    · intro _ _ _; exact Finset.mem_univ _
    · intro p₁ hp₁ hp1nz p₂ hp₂ hp2nz heq
      have hp₁' := Finset.mem_powerset.mp (Finset.mem_sigma.mp hp₁).1
      have hp₂' := Finset.mem_powerset.mp (Finset.mem_sigma.mp hp₂).1
      have h1 : ∀ i : Fin m, p₁.2 i = p₂.2 i := fun i => by
        have := congrFun heq i.castSucc
        simpa [Fin.snoc_castSucc] using this
      have h2 : p₁.2 = p₂.2 := funext h1
      have hsup1 : Finset.univ.sup p₁.2 = p₁.1 := by
        by_contra hne
        simp [hne] at hp1nz
      have hsup2 : Finset.univ.sup p₂.2 = p₂.1 := by
        by_contra hne
        simp [hne] at hp2nz
      have hfst : p₁.1 = p₂.1 := by rw [← hsup1, ← hsup2, h2]
      exact Sigma.ext hfst (heq_of_eq h2)
    · intro g _ hgnz
      have hcond : (∀ i j, i ≠ j → Disjoint (g i) (g j)) ∧ Finset.univ.sup g = S := by
        by_contra hnc; simp [hnc] at hgnz
      let f : Fin m → Finset (Fin M) := Fin.init g
      let A : Finset (Fin M) := Finset.univ.sup f
      have hAsub : A ⊆ S := by
        rw [← hcond.2]
        exact Finset.sup_le fun i _ => Finset.le_sup (f := g) (Finset.mem_univ i.castSucc)
      have hdisj_f : ∀ i j, i ≠ j → Disjoint (f i) (f j) :=
        fun i j hij => hcond.1 i.castSucc j.castSucc (Fin.castSucc_injective m |>.ne hij)
      have hlast : S \ A = g (Fin.last m) := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_sup, Finset.mem_univ, true_and, f, A]
        constructor
        · intro ⟨hxS, hnx⟩
          rw [← hcond.2, Finset.mem_sup] at hxS
          obtain ⟨k, _, hxk⟩ := hxS
          by_cases hk : k = Fin.last m
          · subst hk; exact hxk
          · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hk
            exact absurd ⟨j, hxk⟩ hnx
        · intro hxk
          refine ⟨?_, fun ⟨j, hxj⟩ => ?_⟩
          · rw [← hcond.2]; exact Finset.mem_sup.mpr ⟨Fin.last m, Finset.mem_univ _, hxk⟩
          · exact Finset.disjoint_left.mp
              (hcond.1 j.castSucc (Fin.last m) (Fin.castSucc_lt_last j).ne) hxj hxk
      refine ⟨Sigma.mk A f, Finset.mem_sigma.mpr ⟨Finset.mem_powerset.mpr hAsub,
        Finset.mem_univ _⟩, ?_, ?_⟩
      · rw [if_pos ⟨hdisj_f, rfl⟩]
        intro h0
        apply hgnz
        rw [if_pos hcond, Fin.prod_univ_castSucc, ← hlast]
        exact h0
      · ext i x
        by_cases hi : i = Fin.last m
        · subst hi; simp [hlast]
        · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hi
          simp [Fin.snoc_castSucc, f, Fin.init]
    · intro p hp hpnz
      have hAsub := Finset.mem_powerset.mp (Finset.mem_sigma.mp hp).1
      have hcond1 : (∀ i j, i ≠ j → Disjoint (p.2 i) (p.2 j)) ∧
          Finset.univ.sup p.2 = p.1 := by
        by_contra hnc; simp [hnc] at hpnz
      have hcond2 : (∀ i j, i ≠ j →
            Disjoint (Fin.snoc (α := fun _ => Finset (Fin M)) p.2 (S \ p.1) i)
              (Fin.snoc (α := fun _ => Finset (Fin M)) p.2 (S \ p.1) j)) ∧
          Finset.univ.sup (Fin.snoc (α := fun _ => Finset (Fin M)) p.2 (S \ p.1)) = S := by
        refine ⟨?_, ?_⟩
        · intro i j hij
          by_cases hi : i = Fin.last m
          · subst hi
            by_cases hj : j = Fin.last m
            · subst hj; exact absurd rfl hij
            · obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.mpr hj
              simp only [Fin.snoc_last, Fin.snoc_castSucc]
              exact Finset.disjoint_left.mpr fun x hxs hxj => (Finset.mem_sdiff.mp hxs).2
                (by rw [← hcond1.2]; exact Finset.mem_sup.mpr ⟨j', Finset.mem_univ _, hxj⟩)
          · obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.mpr hi
            by_cases hj : j = Fin.last m
            · subst hj
              simp only [Fin.snoc_last, Fin.snoc_castSucc]
              exact Finset.disjoint_left.mpr fun x hxi hxs => (Finset.mem_sdiff.mp hxs).2
                (by rw [← hcond1.2]; exact Finset.mem_sup.mpr ⟨i', Finset.mem_univ _, hxi⟩)
            · obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.mpr hj
              simp only [Fin.snoc_castSucc]
              exact hcond1.1 i' j' (fun h => hij (congrArg Fin.castSucc h))
        · ext x
          simp only [Finset.mem_sup, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨i, hi⟩
            by_cases hi' : i = Fin.last m
            · subst hi'; simp only [Fin.snoc_last] at hi; exact (Finset.mem_sdiff.mp hi).1
            · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hi'
              simp only [Fin.snoc_castSucc] at hi
              have hxA : x ∈ p.1 := by
                rw [← hcond1.2]; exact Finset.mem_sup.mpr ⟨j, Finset.mem_univ _, hi⟩
              exact hAsub hxA
          · intro hxS
            by_cases hxA : x ∈ p.1
            · rw [← hcond1.2, Finset.mem_sup] at hxA
              obtain ⟨j, _, hxj⟩ := hxA
              exact ⟨j.castSucc, by simpa [Fin.snoc_castSucc] using hxj⟩
            · exact ⟨Fin.last m, by simpa using Finset.mem_sdiff.mpr ⟨hxS, hxA⟩⟩
      rw [if_pos hcond1, if_pos hcond2, Fin.prod_univ_castSucc]
      simp [Fin.snoc_castSucc]

/-- **Lemma (`lem:partitions`)**: For `L ∈ m`, `(exp L).coeff univ` equals the sum over
all set partitions `π` of `Finset.univ` of `∏ S ∈ π.parts, L.coeff S`. -/
theorem exp_coeff_univ {L : SquarefreePoly M} (hL : L.coeff ∅ = 0) :
    (exp L).coeff Finset.univ =
      ∑ π : Finpartition (Finset.univ : Finset (Fin M)), ∏ S ∈ π.parts, L.coeff S := by
  classical
  simp only [exp, finset_sum_coeff, smul_coeff, pow_coeff_eq_sum_ordered L]
  have hpart : ∀ π : Finpartition (Finset.univ : Finset (Fin M)), π.parts.card < M + 1 := by
    intro π
    have hsum : ∑ S ∈ π.parts, (id S).card = M := by
      rw [← Finset.card_biUnion (fun A hA B hB hAB => π.disjoint hA hB hAB),
        π.biUnion_parts, Finset.card_univ, Fintype.card_fin]
    have hle : π.parts.card ≤ ∑ S ∈ π.parts, S.card := by
      simpa using Finset.sum_le_sum fun S hS =>
        Nat.succ_le_of_lt (Finset.card_pos.mpr (π.nonempty_of_mem_parts hS))
    change ∑ S ∈ π.parts, S.card = M at hsum
    omega
  have hm_eq : ∀ m : ℕ,
      (m.factorial : ℚ)⁻¹ *
          (∑ f : Fin m → Finset (Fin M),
            if (∀ i j, i ≠ j → Disjoint (f i) (f j)) ∧ Finset.univ.sup f = Finset.univ
            then ∏ i, L.coeff (f i) else 0) =
        ∑ π ∈ Finset.univ.filter (fun π : Finpartition (Finset.univ : Finset (Fin M)) =>
            π.parts.card = m),
          ∏ S ∈ π.parts, L.coeff S := by
    intro m
    rw [Finset.mul_sum]
    have hrhs :
        (∑ π ∈ Finset.univ.filter (fun π : Finpartition (Finset.univ : Finset (Fin M)) =>
              π.parts.card = m), ∏ S ∈ π.parts, L.coeff S) =
          ∑ p ∈ (Finset.univ.filter (fun π : Finpartition (Finset.univ : Finset (Fin M)) =>
                π.parts.card = m)).sigma
              (fun π => (Finset.univ : Finset (Fin m ≃ π.parts))),
            ((m.factorial : ℚ)⁻¹ * ∏ S ∈ p.1.parts, L.coeff S) := by
      conv_rhs =>
        rw [← Finset.sum_sigma'
          (f := fun (π : Finpartition (Finset.univ : Finset (Fin M))) (_ : Fin m ≃ π.parts) =>
            (m.factorial : ℚ)⁻¹ * ∏ S ∈ π.parts, L.coeff S)]
      refine Finset.sum_congr rfl fun π hπ => ?_
      have hcard : π.parts.card = m := (Finset.mem_filter.mp hπ).2
      have heq_card : Fintype.card (Fin m ≃ π.parts) = m.factorial := by
        have e0 : (Fin m ≃ π.parts) ≃ Equiv.Perm (Fin m) :=
          Equiv.equivCongr (Equiv.refl (Fin m))
            (Fintype.equivOfCardEq (by simp [hcard])).symm
        rw [Fintype.card_congr e0, Fintype.card_perm, Fintype.card_fin]
      rw [Finset.sum_const, Finset.card_univ, heq_card, nsmul_eq_mul,
        ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), one_mul]
    rw [hrhs]
    symm
    refine Finset.sum_bij_ne_zero (fun p _ _ => fun i => (p.2 i).1) ?_ ?_ ?_ ?_
    · intro _ _ _; exact Finset.mem_univ _
    · intro p₁ hp₁ _ p₂ hp₂ _ heq
      have hparts : p₁.1.parts = p₂.1.parts := by
        ext S
        constructor
        · intro hS
          obtain ⟨i, hi⟩ := p₁.2.surjective ⟨S, hS⟩
          have hval : (p₁.2 i).1 = S := congrArg Subtype.val hi
          rw [← hval, congrFun heq i]
          exact (p₂.2 i).2
        · intro hS
          obtain ⟨j, hj⟩ := p₂.2.surjective ⟨S, hS⟩
          have hval : (p₂.2 j).1 = S := congrArg Subtype.val hj
          rw [← hval, ← congrFun heq j]
          exact (p₁.2 j).2
      have hπ : p₁.1 = p₂.1 := Finpartition.ext hparts
      cases p₁ with | mk π₁ e₁ =>
      cases p₂ with | mk π₂ e₂ =>
      dsimp at hπ
      subst hπ
      have he : e₁ = e₂ := Equiv.ext fun i => Subtype.ext (congrFun heq i)
      subst he
      rfl
    · intro f _ hfnz
      have hcond : (∀ i j, i ≠ j → Disjoint (f i) (f j)) ∧
          Finset.univ.sup f = Finset.univ := by
        by_contra hnc; simp [hnc] at hfnz
      have hne : ∀ i, f i ≠ ∅ := fun i hi => by
        apply hfnz
        rw [if_pos hcond, Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi, hL]), mul_zero]
      let π : Finpartition (Finset.univ : Finset (Fin M)) :=
        { parts := Finset.univ.image f
          supIndep := by
            rw [Finset.supIndep_iff_pairwiseDisjoint]
            intro A hA B hB hAB
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hA
            obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hB
            exact hcond.1 i j (fun hij => hAB (congrArg f hij))
          sup_parts := by rw [Finset.sup_image]; exact hcond.2
          bot_notMem := by
            simp only [Finset.bot_eq_empty, Finset.mem_image, Finset.mem_univ, true_and,
              not_exists]
            exact fun i hi => hne i hi }
      have hinj : Function.Injective f := fun i j hij => by
        by_contra hne_ij
        have hd := hcond.1 i j hne_ij
        rw [hij, Finset.disjoint_self_iff_empty] at hd
        exact hne j hd
      have hcard : π.parts.card = m := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
      let e : Fin m ≃ π.parts :=
        Equiv.ofBijective (fun i => ⟨f i, Finset.mem_image_of_mem f (Finset.mem_univ i)⟩)
          ⟨fun i j h => hinj (congrArg Subtype.val h),
           fun ⟨S, hS⟩ => by
             obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hS
             exact ⟨i, rfl⟩⟩
      refine ⟨Sigma.mk π e, Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hcard⟩, Finset.mem_univ _⟩, ?_, rfl⟩
      intro h0
      apply hfnz
      rw [if_pos hcond]
      have hprod : (∏ i, L.coeff (f i)) = ∏ S ∈ π.parts, L.coeff S := by
        rw [← Finset.prod_coe_sort π.parts (fun S => L.coeff S),
          ← Fintype.prod_equiv e (fun i => L.coeff (e i).1) (fun S => L.coeff S.1) fun _ => rfl]
        rfl
      rw [hprod]
      exact h0
    · intro p _ _
      obtain ⟨π, e⟩ := p
      have hcond : (∀ i j : Fin m, i ≠ j → Disjoint (e i).1 (e j).1) ∧
          Finset.univ.sup (fun i => (e i).1) = Finset.univ := by
        refine ⟨fun i j hij => ?_, ?_⟩
        · exact π.disjoint (e i).2 (e j).2 (fun h => hij (e.injective (Subtype.ext h)))
        · have himg : Finset.univ.image (fun i => (e i).1) = π.parts := by
            ext S
            simp only [Finset.mem_image, Finset.mem_univ, true_and]
            exact ⟨fun ⟨i, hi⟩ => hi ▸ (e i).2,
              fun hS => ⟨e.symm ⟨S, hS⟩, by simp⟩⟩
          have hsup : (Finset.univ.image (fun i => (e i).1)).sup id =
              Finset.univ.sup (fun i => (e i).1) := by
            rw [Finset.sup_image]; rfl
          rw [← hsup, himg]
          exact π.sup_parts
      rw [if_pos hcond]
      congr 1
      exact ((Fintype.prod_equiv e (fun i => L.coeff (e i).1) (fun S => L.coeff S.1)
        fun _ => rfl).trans (Finset.prod_coe_sort π.parts (fun S => L.coeff S))).symm
  rw [Finset.sum_congr rfl fun m _ => hm_eq m]
  exact Finset.sum_fiberwise_of_maps_to
    (fun π _ => Finset.mem_range.mpr (hpart π)) (fun π => ∏ S ∈ π.parts, L.coeff S)

/-- Partition expansion (`lem:partitions`): for `F` with `F.coeff ∅ = 1` and `L = log1p (F - 1)`,
`F.coeff univ = ∑ π : Finpartition univ, ∏ S ∈ π.parts, L.coeff S`. -/
theorem partition_expansion {F : SquarefreePoly M} (hF : F.coeff ∅ = 1) :
    F.coeff Finset.univ =
      ∑ π : Finpartition (Finset.univ : Finset (Fin M)),
        ∏ S ∈ π.parts, (log1p (F - 1)).coeff S := by
  have hF1 : (F - 1).coeff ∅ = 0 := by simp [hF]
  rw [← exp_coeff_univ (log1p_coeff_empty (F - 1) hF1), exp_log1p hF1]
  simp

end Partitions

end SquarefreePoly

end SquarefreeRing

section Pfaffian

/-- A fixed-point-free involution on `α`, representing a perfect matching of `α`. -/
@[ext]
structure FpfInvolution (α : Type*) where
  toPerm : Equiv.Perm α
  sq_eq_one : toPerm * toPerm = 1
  no_fixed : ∀ x, toPerm x ≠ x

namespace FpfInvolution

section Basic

variable {α : Type*}

lemma apply_apply (μ : FpfInvolution α) (x : α) : μ.toPerm (μ.toPerm x) = x := by
  have := congrArg (fun p : Equiv.Perm α => p x) μ.sq_eq_one
  simpa using this

lemma inv_eq (μ : FpfInvolution α) : μ.toPerm⁻¹ = μ.toPerm :=
  inv_eq_of_mul_eq_one_left μ.sq_eq_one

lemma eq_iff_symm (μ : FpfInvolution α) (x y : α) : μ.toPerm x = y ↔ μ.toPerm y = x := by
  constructor <;> intro h <;> subst h <;> exact μ.apply_apply _

instance [Fintype α] [DecidableEq α] : DecidableEq (FpfInvolution α) :=
  fun a b => decidable_of_iff (a.toPerm = b.toPerm) FpfInvolution.ext_iff.symm

instance [Fintype α] [DecidableEq α] : Fintype (FpfInvolution α) :=
  Fintype.ofEquiv {σ : Equiv.Perm α // σ * σ = 1 ∧ ∀ x, σ x ≠ x}
    { toFun := fun ⟨σ, h1, h2⟩ => ⟨σ, h1, h2⟩
      invFun := fun ⟨σ, h1, h2⟩ => ⟨σ, h1, h2⟩
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }

end Basic

section Pairs

variable {α : Type*} [Fintype α] [LinearOrder α]

/-- The set of ordered pairs `(x, y)` with `x < y` and `μ x = y`. -/
def pairs (μ : FpfInvolution α) : Finset (α × α) :=
  Finset.univ.filter (fun p => p.1 < p.2 ∧ μ.toPerm p.1 = p.2)

lemma mem_pairs {μ : FpfInvolution α} {p : α × α} :
    p ∈ μ.pairs ↔ p.1 < p.2 ∧ μ.toPerm p.1 = p.2 := by
  simp [pairs]

/-- Bijection between `μ.pairs × Fin 2` and `α`. -/
def pairEquiv (μ : FpfInvolution α) : μ.pairs × Fin 2 ≃ α where
  toFun := fun ⟨p, j⟩ => if j = 0 then p.1.1 else p.1.2
  invFun := fun x =>
    if h : x < μ.toPerm x then
      (⟨(x, μ.toPerm x), mem_pairs.mpr ⟨h, rfl⟩⟩, 0)
    else
      have hlt : μ.toPerm x < x :=
        lt_of_le_of_ne (not_lt.mp h) (μ.no_fixed x)
      (⟨(μ.toPerm x, x), mem_pairs.mpr ⟨hlt, μ.apply_apply x⟩⟩, 1)
  left_inv := by
    rintro ⟨⟨⟨x, y⟩, hp⟩, j⟩
    obtain ⟨hxy, hμ⟩ := mem_pairs.mp hp
    dsimp at hxy hμ
    fin_cases j
    · simp [hxy, hμ]
    · have hy_eq : μ.toPerm y = x := by rw [← hμ, μ.apply_apply]
      simp [hy_eq, not_lt.mpr hxy.le]
  right_inv := by
    intro x
    by_cases h : x < μ.toPerm x <;> simp [h]

lemma card_eq_two_mul_pairs (μ : FpfInvolution α) : Fintype.card α = 2 * μ.pairs.card := by
  have h := Fintype.card_congr μ.pairEquiv.symm
  simpa [Fintype.card_prod, Fintype.card_fin, mul_comm] using h

end Pairs

end FpfInvolution

section PfaffianDef

variable {α : Type*} [Fintype α] [LinearOrder α]

/-- Standard sorted equivalence `Fin m × Fin 2 ≃ α` when `card α = 2 * m`. -/
def stdEquiv (α : Type*) [Fintype α] [LinearOrder α] (m : ℕ)
    (hm : Fintype.card α = 2 * m) : Fin m × Fin 2 ≃ α :=
  finProdFinEquiv.trans
    ((Fin.castOrderIso (by omega : m * 2 = Fintype.card α)).toEquiv.trans
      (((Finset.univ : Finset α).orderIsoOfFin Finset.card_univ).toEquiv.trans
        (Equiv.subtypeUnivEquiv Finset.mem_univ)))

/-- Canonical pair-listing equivalence `Fin μ.pairs.card × Fin 2 ≃ α`. -/
noncomputable def FpfInvolution.canonicalEquiv (μ : FpfInvolution α) :
    Fin μ.pairs.card × Fin 2 ≃ α :=
  (μ.pairs.equivFin.symm.prodCongr (Equiv.refl (Fin 2))).trans μ.pairEquiv

/-- The permutation of `α` comparing the canonical listing of `μ` to the sorted order. -/
noncomputable def FpfInvolution.listingPerm (μ : FpfInvolution α) : Equiv.Perm α :=
  (stdEquiv α μ.pairs.card μ.card_eq_two_mul_pairs).symm.trans μ.canonicalEquiv

/-- The Pfaffian sign `sgn(μ) ∈ {1, -1}` of a fixed-point-free involution `μ`. -/
noncomputable def FpfInvolution.sign (μ : FpfInvolution α) : ℤˣ :=
  Equiv.Perm.sign μ.listingPerm

/-- The Pfaffian of a matrix `A : Matrix α α R`. -/
noncomputable def pfaffian {R : Type*} [CommRing R] (A : Matrix α α R) : R :=
  ∑ μ : FpfInvolution α, μ.sign • ∏ p ∈ μ.pairs, A p.1 p.2

private lemma sign_prodCongrLeft_const {m : ℕ} (τ : Equiv.Perm (Fin m)) :
    Equiv.Perm.sign (Equiv.prodCongrLeft (fun _ : Fin 2 => τ)) = 1 := by
  rw [Equiv.Perm.sign_prodCongrLeft]
  simp

/-- Any bijection `e : Fin m × Fin 2 ≃ α` whose pairs `{e (k, 0), e (k, 1)}` match `μ`
gives the same signed product as `μ.sign • ∏ p ∈ μ.pairs, A p.1 p.2`. -/
lemma pfaffian_term_eq_of_equiv {R : Type*} [CommRing R] {A : Matrix α α R}
    (hskew : ∀ i j, A i j = -A j i) (μ : FpfInvolution α) (m : ℕ)
    (hm : Fintype.card α = 2 * m) (e : Fin m × Fin 2 ≃ α)
    (he : ∀ k, μ.toPerm (e (k, 0)) = e (k, 1)) :
    Equiv.Perm.sign ((stdEquiv α m hm).symm.trans e) •
        ∏ k : Fin m, A (e (k, 0)) (e (k, 1)) =
      μ.sign • ∏ p ∈ μ.pairs, A p.1 p.2 := by
  obtain rfl : m = μ.pairs.card := by
    have := μ.card_eq_two_mul_pairs
    omega
  let σ_flip : Fin μ.pairs.card → Equiv.Perm (Fin 2) :=
    fun k => if e (k, 0) < e (k, 1) then 1 else Equiv.swap 0 1
  let e' : Fin μ.pairs.card × Fin 2 ≃ α :=
    (Equiv.prodCongrRight σ_flip).trans e
  have he'_lt : ∀ k, e' (k, 0) < e' (k, 1) := by
    intro k
    dsimp [e', σ_flip]
    split_ifs with h
    · simpa using h
    · have hne : e (k, 0) ≠ e (k, 1) := fun heq => by
        have := e.injective heq
        simp at this
      simpa using lt_of_le_of_ne (not_lt.mp h) hne.symm
  have he'_μ : ∀ k, μ.toPerm (e' (k, 0)) = e' (k, 1) := by
    intro k
    dsimp [e', σ_flip]
    split_ifs with h
    · simpa using he k
    · simpa [← he k] using μ.apply_apply (e (k, 0))
  have hprod_flip :
      (∏ k : Fin μ.pairs.card, A (e (k, 0)) (e (k, 1))) =
        (∏ k : Fin μ.pairs.card, Equiv.Perm.sign (σ_flip k)) •
          ∏ k : Fin μ.pairs.card, A (e' (k, 0)) (e' (k, 1)) := by
    have hpt : ∀ k : Fin μ.pairs.card,
        A (e (k, 0)) (e (k, 1)) =
          Equiv.Perm.sign (σ_flip k) • A (e' (k, 0)) (e' (k, 1)) := by
      intro k
      dsimp [e', σ_flip]
      split_ifs with h
      · simp
      · simp [hskew (e (k, 0)) (e (k, 1))]
    simp_rw [hpt, Units.smul_def, zsmul_eq_mul, Finset.prod_mul_distrib,
      ← Int.cast_prod, Units.coe_prod]
  have hsign_flip :
      Equiv.Perm.sign ((stdEquiv α μ.pairs.card hm).symm.trans e') =
        Equiv.Perm.sign ((stdEquiv α μ.pairs.card hm).symm.trans e) *
          ∏ k : Fin μ.pairs.card, Equiv.Perm.sign (σ_flip k) := by
    have hmul :
        (stdEquiv α μ.pairs.card hm).symm.trans e' =
          ((stdEquiv α μ.pairs.card hm).symm.trans e) *
            ((stdEquiv α μ.pairs.card hm).permCongr (Equiv.prodCongrRight σ_flip)) := by
      ext x
      simp [e', Equiv.Perm.mul_apply]
    rw [hmul, map_mul, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_prodCongrRight]
  have hstep1 :
      Equiv.Perm.sign ((stdEquiv α μ.pairs.card hm).symm.trans e) •
          ∏ k : Fin μ.pairs.card, A (e (k, 0)) (e (k, 1)) =
        Equiv.Perm.sign ((stdEquiv α μ.pairs.card hm).symm.trans e') •
          ∏ k : Fin μ.pairs.card, A (e' (k, 0)) (e' (k, 1)) := by
    rw [hprod_flip, smul_smul, ← hsign_flip]
  rw [hstep1]
  let toPair : Fin μ.pairs.card → μ.pairs :=
    fun k => ⟨(e' (k, 0), e' (k, 1)), FpfInvolution.mem_pairs.mpr ⟨he'_lt k, he'_μ k⟩⟩
  have hbij : Function.Bijective toPair := by
    refine ⟨?_, ?_⟩
    · intro k₁ k₂ h
      have h0 : e' (k₁, 0) = e' (k₂, 0) := congrArg (fun p : μ.pairs => p.1.1) h
      exact congrArg Prod.fst (e'.injective h0)
    · rintro ⟨⟨x, y⟩, hp⟩
      obtain ⟨⟨k, j⟩, hx⟩ := e'.surjective x
      fin_cases j <;> dsimp at hx
      · refine ⟨k, Subtype.ext (Prod.ext hx ?_)⟩
        dsimp [toPair]
        rw [← he'_μ k, hx]
        exact (FpfInvolution.mem_pairs.mp hp).2
      · exfalso
        have hlt1 : e' (k, 0) < x := hx ▸ he'_lt k
        have hμ1 : μ.toPerm x = e' (k, 0) := by
          rw [← hx, ← he'_μ k, μ.apply_apply]
        have hlt2 : x < y := (FpfInvolution.mem_pairs.mp hp).1
        have hμ2 : μ.toPerm x = y := (FpfInvolution.mem_pairs.mp hp).2
        rw [hμ1] at hμ2
        exact lt_asymm hlt1 (hμ2 ▸ hlt2)
  let e_pairs : Fin μ.pairs.card ≃ μ.pairs := Equiv.ofBijective toPair hbij
  let τ : Equiv.Perm (Fin μ.pairs.card) :=
    e_pairs.trans μ.pairs.equivFin
  have he'_canon :
      e' = (Equiv.prodCongrLeft (fun _ : Fin 2 => τ)).trans μ.canonicalEquiv := by
    ext ⟨k, j⟩
    fin_cases j
    · simp [FpfInvolution.canonicalEquiv, FpfInvolution.pairEquiv, τ, e_pairs, toPair]
    · simp [FpfInvolution.canonicalEquiv, FpfInvolution.pairEquiv, τ, e_pairs, toPair]
  have hprod_canon :
      (∏ k : Fin μ.pairs.card, A (e' (k, 0)) (e' (k, 1))) = ∏ p ∈ μ.pairs, A p.1 p.2 := by
    rw [← Finset.prod_coe_sort μ.pairs (fun p => A p.1 p.2)]
    exact Fintype.prod_equiv e_pairs (fun k => A (e' (k, 0)) (e' (k, 1)))
      (fun p => A p.1.1 p.1.2) fun k => rfl
  have hsign_canon :
      Equiv.Perm.sign ((stdEquiv α μ.pairs.card hm).symm.trans e') = μ.sign := by
    have hmul :
        (stdEquiv α μ.pairs.card hm).symm.trans e' =
          μ.listingPerm *
            ((stdEquiv α μ.pairs.card hm).permCongr
              (Equiv.prodCongrLeft (fun _ : Fin 2 => τ))) := by
      ext x
      rw [Equiv.Perm.mul_apply, Equiv.trans_apply, he'_canon]
      simp [FpfInvolution.listingPerm]
    rw [hmul, map_mul, Equiv.Perm.sign_permCongr, sign_prodCongrLeft_const, mul_one]
    rfl
  rw [hsign_canon, hprod_canon]

end PfaffianDef

section PfaffianDet

variable {α : Type*} [Fintype α] [LinearOrder α]

private lemma card_support_cycleOf_ge_two {σ : Equiv.Perm α}
    (hsupp : σ.support = Finset.univ) (x : α) :
    2 ≤ (σ.cycleOf x).support.card := by
  have hx : x ∈ σ.support := hsupp ▸ Finset.mem_univ x
  have hcyc : (σ.cycleOf x).IsCycle := σ.isCycle_cycleOf (Equiv.Perm.mem_support.mp hx)
  exact hcyc.two_le_card_support

private lemma cycleOf_pow_two_ne_one_of_odd {σ : Equiv.Perm α}
    (hsupp : σ.support = Finset.univ) {x : α} (hodd : Odd (σ.cycleOf x).support.card) :
    (σ.cycleOf x) ^ 2 ≠ 1 := by
  have hge := card_support_cycleOf_ge_two hsupp x
  have hx : x ∈ σ.support := hsupp ▸ Finset.mem_univ x
  have hcyc : (σ.cycleOf x).IsCycle := σ.isCycle_cycleOf (Equiv.Perm.mem_support.mp hx)
  intro h2
  have hdvd : orderOf (σ.cycleOf x) ∣ 2 := orderOf_dvd_iff_pow_eq_one.mpr h2
  rw [hcyc.orderOf] at hdvd
  have hle : (σ.cycleOf x).support.card ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
  have heq : (σ.cycleOf x).support.card = 2 := le_antisymm hle hge
  rw [heq] at hodd
  exact (by decide : ¬Odd 2) hodd

private lemma mem_cycleOf_support_iff {σ : Equiv.Perm α} (hsupp : σ.support = Finset.univ)
    {x y : α} : y ∈ (σ.cycleOf x).support ↔ σ.SameCycle x y := by
  rw [Equiv.Perm.mem_support, ne_eq, Equiv.Perm.cycleOf_apply]
  split_ifs with h
  · constructor
    · intro _; exact h
    · intro _; exact Equiv.Perm.mem_support.mp (hsupp ▸ Finset.mem_univ y)
  · simp [h]

private lemma cycleOf_inv_eq_of_mem {σ : Equiv.Perm α} (hsupp : σ.support = Finset.univ)
    {x y : α} (hy : y ∈ (σ.cycleOf x).support) :
    (σ.cycleOf x)⁻¹ y = σ⁻¹ y := by
  have hsc : σ.SameCycle x y := (mem_cycleOf_support_iff hsupp).mp hy
  have hsc' : σ.SameCycle x (σ⁻¹ y) :=
    hsc.trans (⟨-1, by simp⟩)
  rw [Equiv.Perm.inv_eq_iff_eq]
  have hcy : σ.cycleOf x (σ⁻¹ y) = σ (σ⁻¹ y) := by
    rw [Equiv.Perm.cycleOf_apply, if_pos hsc']
  rw [hcy]
  simp

private lemma cycleOf_inv_eq_of_not_mem {σ : Equiv.Perm α} {x y : α}
    (hy : y ∉ (σ.cycleOf x).support) :
    (σ.cycleOf x)⁻¹ y = y := by
  rw [Equiv.Perm.inv_eq_iff_eq]
  exact (Equiv.Perm.notMem_support.mp hy).symm

/-- Reverses the least odd cycle of `σ` while preserving all other cycles. -/
private noncomputable def revOddCycle (σ : Equiv.Perm α) (x₀ : α) : Equiv.Perm α :=
  (σ.cycleOf x₀)⁻¹ * ((σ.cycleOf x₀)⁻¹ * σ)

private lemma revOddCycle_apply_mem {σ : Equiv.Perm α} (hsupp : σ.support = Finset.univ)
    {x₀ y : α} (hy : y ∈ (σ.cycleOf x₀).support) :
    revOddCycle σ x₀ y = σ⁻¹ y := by
  have hsc : σ.SameCycle x₀ y := (mem_cycleOf_support_iff hsupp).mp hy
  have hcy : σ.cycleOf x₀ y = σ y := by rw [Equiv.Perm.cycleOf_apply, if_pos hsc]
  simp only [revOddCycle, Equiv.Perm.mul_apply]
  rw [← hcy]
  change (σ.cycleOf x₀)⁻¹ (((σ.cycleOf x₀)⁻¹ * (σ.cycleOf x₀)) y) = σ⁻¹ y
  rw [inv_mul_cancel, Equiv.Perm.coe_one, id]
  exact cycleOf_inv_eq_of_mem hsupp hy

private lemma revOddCycle_apply_not_mem {σ : Equiv.Perm α} (hsupp : σ.support = Finset.univ)
    {x₀ y : α} (hy : y ∉ (σ.cycleOf x₀).support) :
    revOddCycle σ x₀ y = σ y := by
  have hnot : ¬σ.SameCycle x₀ y := by
    rwa [← mem_cycleOf_support_iff hsupp]
  have hnot_sy : ¬σ.SameCycle x₀ (σ y) := by
    intro h
    exact hnot (h.trans ⟨-1, by simp⟩)
  have hsy : σ y ∉ (σ.cycleOf x₀).support := by
    rwa [mem_cycleOf_support_iff hsupp]
  simp only [revOddCycle, Equiv.Perm.mul_apply]
  rw [cycleOf_inv_eq_of_not_mem hsy, cycleOf_inv_eq_of_not_mem hsy]

private lemma revOddCycle_support {σ : Equiv.Perm α} (hsupp : σ.support = Finset.univ)
    (x₀ : α) : (revOddCycle σ x₀).support = Finset.univ := by
  ext y
  simp only [Equiv.Perm.mem_support, Finset.mem_univ, iff_true]
  by_cases hy : y ∈ (σ.cycleOf x₀).support
  · rw [revOddCycle_apply_mem hsupp hy]
    intro h
    have hy' : σ y = y := (by simpa using congrArg σ h : y = σ y).symm
    exact Equiv.Perm.mem_support.mp (hsupp ▸ Finset.mem_univ y) hy'
  · rw [revOddCycle_apply_not_mem hsupp hy]
    exact Equiv.Perm.mem_support.mp (hsupp ▸ Finset.mem_univ y)

private lemma revOddCycle_sameCycle_iff {σ : Equiv.Perm α} (hsupp : σ.support = Finset.univ)
    (x₀ z w : α) :
    (revOddCycle σ x₀).SameCycle z w ↔ σ.SameCycle z w := by
  have hmem_zpow : ∀ (k : ℤ) (u : α),
      u ∈ (σ.cycleOf x₀).support →
        ((revOddCycle σ x₀) ^ k) u = (σ ^ (-k)) u ∧
          ((revOddCycle σ x₀) ^ k) u ∈ (σ.cycleOf x₀).support := by
    intro k
    induction k using Int.induction_on with
    | zero => intro u hu; simp [hu]
    | succ n ih =>
      intro u hu
      obtain ⟨h1, h2⟩ := ih u hu
      rw [add_comm (n : ℤ) 1, zpow_one_add, Equiv.Perm.mul_apply, h1]
      have hmem' : (σ ^ (-(n : ℤ))) u ∈ (σ.cycleOf x₀).support := h1 ▸ h2
      have hstep := revOddCycle_apply_mem hsupp hmem'
      refine ⟨?_, ?_⟩
      · rw [hstep, neg_add, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
      · rw [hstep, mem_cycleOf_support_iff hsupp]
        exact ((mem_cycleOf_support_iff hsupp).mp hmem').trans ⟨-1, by simp⟩
    | pred n ih =>
      intro u hu
      obtain ⟨h1, h2⟩ := ih u hu
      have hprev : (revOddCycle σ x₀)⁻¹ ((σ ^ (-(-(n : ℤ)))) u) =
          σ ((σ ^ (-(-(n : ℤ)))) u) := by
        have hmem' : (σ ^ (-(-(n : ℤ)))) u ∈ (σ.cycleOf x₀).support := h1 ▸ h2
        have hmem_next : σ ((σ ^ (-(-(n : ℤ)))) u) ∈ (σ.cycleOf x₀).support := by
          rw [mem_cycleOf_support_iff hsupp]
          exact ((mem_cycleOf_support_iff hsupp).mp hmem').trans ⟨1, by simp⟩
        rw [Equiv.Perm.inv_eq_iff_eq, revOddCycle_apply_mem hsupp hmem_next]
        simp
      rw [sub_eq_neg_add, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, h1, hprev]
      refine ⟨?_, ?_⟩
      · have : -(-1 + -(n : ℤ)) = 1 + (n : ℤ) := by ring
        rw [this, zpow_one_add, Equiv.Perm.mul_apply]
        simp
      · rw [mem_cycleOf_support_iff hsupp]
        have hmem' : (σ ^ (-(-(n : ℤ)))) u ∈ (σ.cycleOf x₀).support := h1 ▸ h2
        exact ((mem_cycleOf_support_iff hsupp).mp hmem').trans ⟨1, by simp⟩
  have hnot_zpow : ∀ (k : ℤ) (u : α),
      u ∉ (σ.cycleOf x₀).support →
        ((revOddCycle σ x₀) ^ k) u = (σ ^ k) u ∧
          ((revOddCycle σ x₀) ^ k) u ∉ (σ.cycleOf x₀).support := by
    intro k
    induction k using Int.induction_on with
    | zero => intro u hu; simp [hu]
    | succ n ih =>
      intro u hu
      obtain ⟨h1, h2⟩ := ih u hu
      rw [add_comm (n : ℤ) 1, zpow_one_add, Equiv.Perm.mul_apply, h1]
      have hmem' : (σ ^ (n : ℤ)) u ∉ (σ.cycleOf x₀).support := h1 ▸ h2
      have hstep := revOddCycle_apply_not_mem hsupp hmem'
      refine ⟨?_, ?_⟩
      · rw [hstep, ← Equiv.Perm.mul_apply, ← zpow_one_add, add_comm]
      · rw [hstep, mem_cycleOf_support_iff hsupp]
        intro hsc
        apply hmem'
        rw [mem_cycleOf_support_iff hsupp]
        exact hsc.trans ⟨-1, by simp⟩
    | pred n ih =>
      intro u hu
      obtain ⟨h1, h2⟩ := ih u hu
      have hmem' : (σ ^ (-(n : ℤ))) u ∉ (σ.cycleOf x₀).support := h1 ▸ h2
      have hmem_prev : σ⁻¹ ((σ ^ (-(n : ℤ))) u) ∉ (σ.cycleOf x₀).support := by
        rw [mem_cycleOf_support_iff hsupp]
        intro hsc
        apply hmem'
        rw [mem_cycleOf_support_iff hsupp]
        exact hsc.trans ⟨1, by simp⟩
      have hstep : (revOddCycle σ x₀)⁻¹ ((σ ^ (-(n : ℤ))) u) =
          σ⁻¹ ((σ ^ (-(n : ℤ))) u) := by
        rw [Equiv.Perm.inv_eq_iff_eq, revOddCycle_apply_not_mem hsupp hmem_prev]
        simp
      rw [sub_eq_neg_add, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, h1, hstep]
      refine ⟨?_, ?_⟩
      · rw [← Equiv.Perm.mul_apply, ← zpow_neg_one, ← zpow_add]
      · exact hmem_prev
  by_cases hz : z ∈ (σ.cycleOf x₀).support
  · constructor
    · rintro ⟨k, rfl⟩
      exact ⟨-k, (hmem_zpow k z hz).1.symm⟩
    · rintro ⟨k, rfl⟩
      exact ⟨-k, by simpa using (hmem_zpow (-k) z hz).1⟩
  · constructor
    · rintro ⟨k, rfl⟩
      exact ⟨k, (hnot_zpow k z hz).1.symm⟩
    · rintro ⟨k, rfl⟩
      exact ⟨k, (hnot_zpow k z hz).1⟩

private lemma revOddCycle_cycleOf_support {σ : Equiv.Perm α} (hsupp : σ.support = Finset.univ)
    (x₀ z : α) :
    ((revOddCycle σ x₀).cycleOf z).support = (σ.cycleOf z).support := by
  ext w
  rw [mem_cycleOf_support_iff (revOddCycle_support hsupp x₀), mem_cycleOf_support_iff hsupp]
  exact revOddCycle_sameCycle_iff hsupp x₀ z w

private lemma revOddCycle_cycleOf_eq_inv {σ : Equiv.Perm α} (hsupp : σ.support = Finset.univ)
    (x₀ : α) :
    (revOddCycle σ x₀).cycleOf x₀ = (σ.cycleOf x₀)⁻¹ := by
  ext y
  by_cases hy : y ∈ (σ.cycleOf x₀).support
  · have hsc : (revOddCycle σ x₀).SameCycle x₀ y :=
      (revOddCycle_sameCycle_iff hsupp x₀ x₀ y).mpr ((mem_cycleOf_support_iff hsupp).mp hy)
    rw [Equiv.Perm.cycleOf_apply, if_pos hsc, revOddCycle_apply_mem hsupp hy,
      cycleOf_inv_eq_of_mem hsupp hy]
  · have hsc : ¬(revOddCycle σ x₀).SameCycle x₀ y := by
      rw [revOddCycle_sameCycle_iff hsupp x₀ x₀ y, ← mem_cycleOf_support_iff hsupp]
      exact hy
    rw [Equiv.Perm.cycleOf_apply, if_neg hsc, cycleOf_inv_eq_of_not_mem hy]

private lemma revOddCycle_sign {σ : Equiv.Perm α} (x₀ : α) :
    Equiv.Perm.sign (revOddCycle σ x₀) = Equiv.Perm.sign σ := by
  simp only [revOddCycle, map_mul, map_inv]
  have h : (Equiv.Perm.sign (σ.cycleOf x₀))⁻¹ *
      (Equiv.Perm.sign (σ.cycleOf x₀))⁻¹ = 1 := by
    cases Int.units_eq_one_or (Equiv.Perm.sign (σ.cycleOf x₀)) with
    | inl h1 => simp [h1]
    | inr h1 => simp [h1]
  rw [← mul_assoc, h, one_mul]

private lemma revOddCycle_prod {R : Type*} [CommRing R] {A : Matrix α α R}
    (hskew : ∀ i j, A i j = -A j i) {σ : Equiv.Perm α} (hsupp : σ.support = Finset.univ)
    {x₀ : α} (hodd : Odd (σ.cycleOf x₀).support.card) :
    (∏ x : α, A x (revOddCycle σ x₀ x)) = -∏ x : α, A x (σ x) := by
  let S := (σ.cycleOf x₀).support
  rw [← Finset.prod_mul_prod_compl S (fun x => A x (revOddCycle σ x₀ x)),
      ← Finset.prod_mul_prod_compl S (fun x => A x (σ x))]
  have hcompl : ∏ x ∈ Sᶜ, A x (revOddCycle σ x₀ x) = ∏ x ∈ Sᶜ, A x (σ x) := by
    refine Finset.prod_congr rfl fun x hx => ?_
    rw [revOddCycle_apply_not_mem hsupp (Finset.mem_compl.mp hx)]
  have hS : ∏ x ∈ S, A x (revOddCycle σ x₀ x) = -∏ x ∈ S, A x (σ x) := by
    have h1 : ∏ x ∈ S, A x (revOddCycle σ x₀ x) = ∏ x ∈ S, (-A (σ⁻¹ x) x) := by
      refine Finset.prod_congr rfl fun x hx => ?_
      rw [revOddCycle_apply_mem hsupp hx, hskew]
    rw [h1, Finset.prod_neg]
    have hbij : ∏ x ∈ S, A (σ⁻¹ x) x = ∏ x ∈ S, A x (σ x) := by
      refine Finset.prod_bij (fun x _ => σ⁻¹ x) ?_ ?_ ?_ ?_
      · intro x hx
        rw [mem_cycleOf_support_iff hsupp] at hx ⊢
        exact hx.trans ⟨-1, by simp⟩
      · intro x₁ _ x₂ _ h
        exact σ⁻¹.injective h
      · intro y hy
        refine ⟨σ y, ?_, by simp⟩
        rw [mem_cycleOf_support_iff hsupp] at hy ⊢
        exact hy.trans ⟨1, by simp⟩
      · intro x _
        simp
    rw [hbij, hodd.neg_one_pow, neg_one_mul]
  rw [hcompl, hS, neg_mul]

private noncomputable def oddCycleRoot (σ : Equiv.Perm α)
    (h : ∃ x, Odd (σ.cycleOf x).support.card) : α :=
  (Finset.univ.filter (fun x : α => Odd (σ.cycleOf x).support.card)).min'
    (by obtain ⟨x, hx⟩ := h; exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩)

private lemma oddCycleRoot_spec {σ : Equiv.Perm α}
    (h : ∃ x, Odd (σ.cycleOf x).support.card) :
    Odd (σ.cycleOf (oddCycleRoot σ h)).support.card := by
  unfold oddCycleRoot
  exact (Finset.mem_filter.mp
    (Finset.min'_mem (Finset.univ.filter (fun x : α => Odd (σ.cycleOf x).support.card)) _)).2

/-- Determinant of a skew-symmetric matrix equals the sum over permutations with all even cycles. -/
private lemma det_eq_sum_evenCycle {R : Type*} [CommRing R] {A : Matrix α α R}
    (hdiag : ∀ i, A i i = 0) (hskew : ∀ i j, A i j = -A j i) :
    A.det = ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm α =>
        σ.support = Finset.univ ∧ ∀ x, Even (σ.cycleOf x).support.card),
      Equiv.Perm.sign σ • ∏ x : α, A x (σ x) := by
  rw [← Matrix.det_transpose A, Matrix.det_apply]
  have hterm : ∀ σ : Equiv.Perm α,
      (Equiv.Perm.sign σ • ∏ x : α, A.transpose (σ x) x) =
        Equiv.Perm.sign σ • ∏ x : α, A x (σ x) := fun σ => rfl
  rw [Finset.sum_congr rfl fun σ _ => hterm σ]
  let S_fpf : Finset (Equiv.Perm α) :=
    Finset.univ.filter (fun σ : Equiv.Perm α => σ.support = Finset.univ)
  have h1 : (∑ σ : Equiv.Perm α, Equiv.Perm.sign σ • ∏ x : α, A x (σ x)) =
      ∑ σ ∈ S_fpf, Equiv.Perm.sign σ • ∏ x : α, A x (σ x) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun σ : Equiv.Perm α => σ.support = Finset.univ)]
    have hzero : ∀ σ ∈
        Finset.univ.filter (fun σ : Equiv.Perm α => ¬σ.support = Finset.univ),
        Equiv.Perm.sign σ • ∏ x : α, A x (σ x) = 0 := by
      intro σ hσ
      rw [Finset.mem_filter] at hσ
      have hne : ∃ x : α, σ x = x := by
        by_contra h
        push Not at h
        apply hσ.2
        ext x
        simp [Equiv.Perm.mem_support, h x]
      obtain ⟨x, hx⟩ := hne
      have hprod : ∏ y : α, A y (σ y) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ x) (by rw [hx, hdiag])
      simp [hprod]
    rw [Finset.sum_eq_zero hzero, add_zero]
  rw [h1]
  let P_even : Equiv.Perm α → Prop := fun σ => ∀ x, Even (σ.cycleOf x).support.card
  rw [← Finset.sum_filter_add_sum_filter_not S_fpf P_even]
  have hS_even : S_fpf.filter P_even =
      Finset.univ.filter (fun σ : Equiv.Perm α =>
        σ.support = Finset.univ ∧ ∀ x, Even (σ.cycleOf x).support.card) := by
    ext σ; simp [S_fpf, P_even]
  have hodd_sum : ∑ σ ∈ S_fpf.filter (fun σ => ¬P_even σ),
      Equiv.Perm.sign σ • ∏ x : α, A x (σ x) = 0 := by
    let S_odd := S_fpf.filter (fun σ => ¬P_even σ)
    have hex_odd : ∀ σ ∈ S_odd, ∃ x, Odd (σ.cycleOf x).support.card := by
      intro σ hσ
      rw [Finset.mem_filter] at hσ
      have : ∃ x, ¬Even (σ.cycleOf x).support.card := by
        by_contra h; push Not at h; exact hσ.2 h
      obtain ⟨x, hx⟩ := this
      exact ⟨x, Nat.not_even_iff_odd.mp hx⟩
    let g : (σ : Equiv.Perm α) → σ ∈ S_odd → Equiv.Perm α :=
      fun σ hσ => revOddCycle σ (oddCycleRoot σ (hex_odd σ hσ))
    refine Finset.sum_involution g ?_ ?_ ?_ ?_
    · intro σ hσ
      have hsupp : σ.support = Finset.univ :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp hσ).1).2
      let x₀ := oddCycleRoot σ (hex_odd σ hσ)
      have hodd : Odd (σ.cycleOf x₀).support.card := oddCycleRoot_spec (hex_odd σ hσ)
      change Equiv.Perm.sign σ • (∏ x, A x (σ x)) +
          Equiv.Perm.sign (revOddCycle σ x₀) • (∏ x, A x (revOddCycle σ x₀ x)) = 0
      rw [revOddCycle_sign, revOddCycle_prod hskew hsupp hodd]
      simp [smul_neg]
    · intro σ hσ _
      have hsupp : σ.support = Finset.univ :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp hσ).1).2
      let x₀ := oddCycleRoot σ (hex_odd σ hσ)
      have hodd : Odd (σ.cycleOf x₀).support.card := oddCycleRoot_spec (hex_odd σ hσ)
      intro heq
      have hne2 : (σ.cycleOf x₀) ^ 2 ≠ 1 := cycleOf_pow_two_ne_one_of_odd hsupp hodd
      apply hne2
      ext y
      by_cases hy : y ∈ (σ.cycleOf x₀).support
      · have hcy : σ.cycleOf x₀ y = σ y := by
          rw [Equiv.Perm.cycleOf_apply, if_pos ((mem_cycleOf_support_iff hsupp).mp hy)]
        have hsy_mem : σ y ∈ (σ.cycleOf x₀).support := by
          rw [mem_cycleOf_support_iff hsupp]
          exact ((mem_cycleOf_support_iff hsupp).mp hy).trans ⟨1, by simp⟩
        have hcy2 : σ.cycleOf x₀ (σ y) = σ (σ y) := by
          rw [Equiv.Perm.cycleOf_apply, if_pos ((mem_cycleOf_support_iff hsupp).mp hsy_mem)]
        have hrev : revOddCycle σ x₀ y = σ y := congrArg (fun π => π y) heq
        rw [revOddCycle_apply_mem hsupp hy] at hrev
        have hsq : σ (σ y) = y := by
          calc σ (σ y) = σ (σ⁻¹ y) := by rw [← hrev]
            _ = y := by simp
        simp [pow_two, hcy, hcy2, hsq]
      · have hcy : σ.cycleOf x₀ y = y := Equiv.Perm.notMem_support.mp hy
        simp [pow_two, hcy]
    · intro σ hσ
      have hsupp : σ.support = Finset.univ :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp hσ).1).2
      let x₀ := oddCycleRoot σ (hex_odd σ hσ)
      have hsupp' : (revOddCycle σ x₀).support = Finset.univ := revOddCycle_support hsupp x₀
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsupp'⟩, ?_⟩
      intro hev
      obtain ⟨x, hx⟩ := hex_odd σ hσ
      have hne : ¬Even ((revOddCycle σ x₀).cycleOf x).support.card := by
        rw [revOddCycle_cycleOf_support hsupp x₀ x]
        exact Nat.not_even_iff_odd.mpr hx
      exact hne (hev x)
    · intro σ hσ
      have hsupp : σ.support = Finset.univ :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp hσ).1).2
      let x₀ := oddCycleRoot σ (hex_odd σ hσ)
      have hroot_eq : oddCycleRoot (g σ hσ) (hex_odd (g σ hσ) (by
          -- We prove g(σ) ∈ S_odd inline to compute its root.
          have hsupp' := revOddCycle_support hsupp x₀
          refine Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsupp'⟩, ?_⟩
          intro hev
          obtain ⟨x, hx⟩ := hex_odd σ hσ
          rw [← revOddCycle_cycleOf_support hsupp x₀ x] at hx
          exact (Nat.not_even_iff_odd.mpr hx) (hev x))) = x₀ := by
        simp only [oddCycleRoot]
        congr 1
        ext z
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [revOddCycle_cycleOf_support hsupp x₀ z]
      change revOddCycle (revOddCycle σ x₀) (oddCycleRoot (g σ hσ) _) = σ
      rw [hroot_eq, revOddCycle, revOddCycle_cycleOf_eq_inv hsupp x₀, inv_inv]
      simp [revOddCycle]
  rw [hS_even, hodd_sum, add_zero]

/-- Permutations with no fixed points and all cycles of even length. -/
private abbrev EvenCyclePerm (α : Type*) [Fintype α] [LinearOrder α] :=
  {σ : Equiv.Perm α // σ.support = Finset.univ ∧ ∀ x, Even (σ.cycleOf x).support.card}

private noncomputable def cycleMin {σ : Equiv.Perm α} (hsupp : σ.support = Finset.univ)
    (x : α) : α :=
  (σ.cycleOf x).support.min'
    ⟨x, (mem_cycleOf_support_iff hsupp).mpr (Equiv.Perm.SameCycle.refl σ x)⟩

private lemma cycleMin_sameCycle {σ : Equiv.Perm α} (hsupp : σ.support = Finset.univ) (x : α) :
    σ.SameCycle (cycleMin hsupp x) x :=
  ((mem_cycleOf_support_iff hsupp).mp (Finset.min'_mem (σ.cycleOf x).support _)).symm

private lemma cycleMin_eq_of_sameCycle {σ : Equiv.Perm α} (hsupp : σ.support = Finset.univ)
    {x y : α} (h : σ.SameCycle x y) : cycleMin hsupp x = cycleMin hsupp y := by
  simp only [cycleMin, h.cycleOf_eq]

private lemma exists_nat_pow_eq_of_sameCycle {σ : Equiv.Perm α}
    (hsupp : σ.support = Finset.univ) (x : α) :
    ∃ i : ℕ, (σ ^ i) (cycleMin hsupp x) = x := by
  obtain ⟨n, _, _, hn⟩ := (cycleMin_sameCycle hsupp x).exists_pow_eq
  exact ⟨n, hn⟩

private noncomputable def cycleIdx {σ : Equiv.Perm α} (hsupp : σ.support = Finset.univ)
    (x : α) : ℕ :=
  by
    classical
    exact Nat.find (exists_nat_pow_eq_of_sameCycle hsupp x)

private lemma cycleIdx_spec {σ : Equiv.Perm α} (hsupp : σ.support = Finset.univ) (x : α) :
    (σ ^ cycleIdx hsupp x) (cycleMin hsupp x) = x := by
  classical
  exact Nat.find_spec (exists_nat_pow_eq_of_sameCycle hsupp x)

private lemma cycleOf_pow_apply_of_sameCycle {σ : Equiv.Perm α}
    (hsupp : σ.support = Finset.univ) {u : α} (_hu : u ∈ (σ.cycleOf u).support) :
    ∀ n : ℕ, ((σ.cycleOf u) ^ n) u = (σ ^ n) u
  | 0 => rfl
  | n + 1 => by
    rw [pow_succ', Equiv.Perm.mul_apply, cycleOf_pow_apply_of_sameCycle hsupp _hu n]
    rw [pow_succ', Equiv.Perm.mul_apply]
    have hsc : σ.SameCycle u ((σ ^ n) u) := ⟨n, rfl⟩
    rw [Equiv.Perm.cycleOf_apply, if_pos hsc]

private lemma cycleIdx_lt {σ : Equiv.Perm α} (hsupp : σ.support = Finset.univ) (x : α) :
    cycleIdx hsupp x < (σ.cycleOf x).support.card := by
  classical
  let m := cycleMin hsupp x
  let c := σ.cycleOf x
  have hm_mem : m ∈ c.support := Finset.min'_mem (σ.cycleOf x).support _
  have hcm : c = σ.cycleOf m := ((cycleMin_sameCycle hsupp x).cycleOf_eq).symm
  have hcyc : c.IsCycle :=
    σ.isCycle_cycleOf (Equiv.Perm.mem_support.mp (hsupp ▸ Finset.mem_univ x))
  have hpos : 0 < c.support.card := Finset.card_pos.mpr ⟨x,
    (mem_cycleOf_support_iff hsupp).mpr (Equiv.Perm.SameCycle.refl _ _)⟩
  let r := cycleIdx hsupp x % c.support.card
  have hr_lt : r < c.support.card := Nat.mod_lt _ hpos
  have hpow : (σ ^ r) m = x := by
    have hcm' : m ∈ (σ.cycleOf m).support := hcm ▸ hm_mem
    have h1 : (σ ^ r) m = (c ^ r) m := by
      have := (cycleOf_pow_apply_of_sameCycle hsupp hcm' r).symm
      rwa [← hcm] at this
    have h2 : (σ ^ cycleIdx hsupp x) m = (c ^ cycleIdx hsupp x) m := by
      have := (cycleOf_pow_apply_of_sameCycle hsupp hcm' (cycleIdx hsupp x)).symm
      rwa [← hcm] at this
    have hord : orderOf c = c.support.card := hcyc.orderOf
    have hmod : c ^ r = c ^ cycleIdx hsupp x := by
      change c ^ (cycleIdx hsupp x % c.support.card) = c ^ cycleIdx hsupp x
      rw [← hord]
      exact pow_mod_orderOf c (cycleIdx hsupp x)
    rw [h1, hmod, ← h2, cycleIdx_spec]
  exact lt_of_le_of_lt (Nat.find_min' _ hpow) hr_lt

private lemma cycleIdx_eq_of_lt {σ : Equiv.Perm α} (hsupp : σ.support = Finset.univ)
    {x : α} {j : ℕ} (hj : j < (σ.cycleOf x).support.card)
    (hpow : (σ ^ j) (cycleMin hsupp x) = x) :
    j = cycleIdx hsupp x := by
  classical
  have hle : cycleIdx hsupp x ≤ j := Nat.find_min' _ hpow
  by_contra hne
  have hlt : cycleIdx hsupp x < j := lt_of_le_of_ne hle (Ne.symm hne)
  let m := cycleMin hsupp x
  let c := σ.cycleOf x
  have hm_mem : m ∈ c.support := Finset.min'_mem (σ.cycleOf x).support _
  have hcm : c = σ.cycleOf m := ((cycleMin_sameCycle hsupp x).cycleOf_eq).symm
  have hcm' : m ∈ (σ.cycleOf m).support := hcm ▸ hm_mem
  have hcyc : c.IsCycle :=
    σ.isCycle_cycleOf (Equiv.Perm.mem_support.mp (hsupp ▸ Finset.mem_univ x))
  have h1 : (c ^ j) m = (c ^ cycleIdx hsupp x) m := by
    have hj_eq := cycleOf_pow_apply_of_sameCycle hsupp hcm' j
    have hi_eq := cycleOf_pow_apply_of_sameCycle hsupp hcm' (cycleIdx hsupp x)
    rw [← hcm] at hj_eq hi_eq
    rw [hj_eq, hi_eq, hpow, cycleIdx_spec]
  have hdiff : (c ^ (j - cycleIdx hsupp x)) m = m := by
    have hsub : j = (j - cycleIdx hsupp x) + cycleIdx hsupp x := (Nat.sub_add_cancel hle).symm
    have h2 : (c ^ (j - cycleIdx hsupp x)) ((c ^ cycleIdx hsupp x) m) =
        (c ^ cycleIdx hsupp x) m := by
      rw [← Equiv.Perm.mul_apply, ← pow_add, ← hsub, h1]
    have h3 : (c ^ (-(cycleIdx hsupp x : ℤ)))
        ((c ^ (j - cycleIdx hsupp x)) ((c ^ cycleIdx hsupp x) m)) =
        (c ^ (-(cycleIdx hsupp x : ℤ))) ((c ^ cycleIdx hsupp x) m) := congrArg _ h2
    have hcomm : (c ^ (-(cycleIdx hsupp x : ℤ))) * (c ^ (j - cycleIdx hsupp x : ℕ)) *
        (c ^ (cycleIdx hsupp x : ℕ)) = c ^ (j - cycleIdx hsupp x : ℕ) := by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_add, ← zpow_add]
      congr 1; omega
    calc (c ^ (j - cycleIdx hsupp x)) m
        = (c ^ (-(cycleIdx hsupp x : ℤ)) * c ^ (j - cycleIdx hsupp x) *
            c ^ cycleIdx hsupp x) m := by rw [hcomm]
      _ = (c ^ (-(cycleIdx hsupp x : ℤ))) ((c ^ (j - cycleIdx hsupp x))
            ((c ^ cycleIdx hsupp x) m)) := by simp [Equiv.Perm.mul_apply]
      _ = (c ^ (-(cycleIdx hsupp x : ℤ))) ((c ^ cycleIdx hsupp x) m) := h3
      _ = m := by
        rw [← Equiv.Perm.mul_apply, ← zpow_natCast, ← zpow_add]
        simp
  have hpow1 : c ^ (j - cycleIdx hsupp x) = 1 :=
    (hcyc.pow_eq_one_iff' (Equiv.Perm.mem_support.mp hm_mem)).mpr hdiff
  have hdvd : c.support.card ∣ (j - cycleIdx hsupp x) := by
    rw [← hcyc.orderOf]
    exact orderOf_dvd_iff_pow_eq_one.mpr hpow1
  have hle_diff : c.support.card ≤ j - cycleIdx hsupp x :=
    Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hdvd
  have hccard : c.support.card = (σ.cycleOf x).support.card := rfl
  omega

private lemma even_cycleIdx_apply {σ : Equiv.Perm α} (hsupp : σ.support = Finset.univ)
    (heven : ∀ z, Even (σ.cycleOf z).support.card) (x : α) :
    Even (cycleIdx hsupp (σ x)) ↔ ¬Even (cycleIdx hsupp x) := by
  have hsc : σ.SameCycle x (σ x) := ⟨1, by simp⟩
  have hmin : cycleMin hsupp (σ x) = cycleMin hsupp x :=
    (cycleMin_eq_of_sameCycle hsupp hsc).symm
  have hcard : (σ.cycleOf (σ x)).support.card = (σ.cycleOf x).support.card := by
    rw [hsc.cycleOf_eq]
  let k := (σ.cycleOf x).support.card
  have hk_even : Even k := heven x
  have hlt := cycleIdx_lt hsupp x
  by_cases hlast : cycleIdx hsupp x + 1 < k
  · have hpow : (σ ^ (cycleIdx hsupp x + 1)) (cycleMin hsupp (σ x)) = σ x := by
      rw [hmin, pow_succ', Equiv.Perm.mul_apply, cycleIdx_spec]
    have heq : cycleIdx hsupp x + 1 = cycleIdx hsupp (σ x) :=
      cycleIdx_eq_of_lt hsupp (hcard ▸ hlast) hpow
    rw [← heq, Nat.even_add_one]
  · have hlast' : cycleIdx hsupp x + 1 = k := by omega
    have hpos : 0 < k := by omega
    have hpow_k : (σ ^ k) (cycleMin hsupp x) = σ x := by
      rw [← hlast', pow_succ', Equiv.Perm.mul_apply, cycleIdx_spec]
    have hcm : σ.cycleOf x = σ.cycleOf (cycleMin hsupp x) :=
      ((cycleMin_sameCycle hsupp x).cycleOf_eq).symm
    have hcm' : cycleMin hsupp x ∈ (σ.cycleOf (cycleMin hsupp x)).support := by
      rw [← hcm]
      exact Finset.min'_mem (σ.cycleOf x).support _
    have hcyc : (σ.cycleOf x).IsCycle :=
      σ.isCycle_cycleOf (Equiv.Perm.mem_support.mp (hsupp ▸ Finset.mem_univ x))
    have hpow0 : (σ ^ 0) (cycleMin hsupp (σ x)) = σ x := by
      rw [hmin]
      conv_rhs => rw [← hpow_k]
      rw [← cycleOf_pow_apply_of_sameCycle hsupp hcm' k]
      have hk_ord : (σ.cycleOf (cycleMin hsupp x)) ^ k = 1 := by
        rw [← hcm]
        change σ.cycleOf x ^ (σ.cycleOf x).support.card = 1
        rw [← hcyc.orderOf, pow_orderOf_eq_one]
      rw [hk_ord]
      rfl
    have heq : 0 = cycleIdx hsupp (σ x) :=
      cycleIdx_eq_of_lt hsupp (hcard ▸ hpos) hpow0
    rw [← heq]
    have hodd_x : ¬Even (cycleIdx hsupp x) := by
      intro hx
      have : Even (cycleIdx hsupp x + 1) := hlast' ▸ hk_even
      rw [Nat.even_add_one] at this
      exact this hx
    simp [hodd_x]

private lemma even_cycleIdx_inv_apply {σ : Equiv.Perm α} (hsupp : σ.support = Finset.univ)
    (heven : ∀ z, Even (σ.cycleOf z).support.card) (x : α) :
    Even (cycleIdx hsupp (σ⁻¹ x)) ↔ ¬Even (cycleIdx hsupp x) := by
  have h := even_cycleIdx_apply hsupp heven (σ⁻¹ x)
  have hinv : σ (σ⁻¹ x) = x := by simp
  rw [hinv] at h
  tauto

private noncomputable def toFpfPair (σ : EvenCyclePerm α) :
    FpfInvolution α × FpfInvolution α :=
  let hsupp := σ.2.1
  let heven := σ.2.2
  let f1 : α → α := fun x => if Even (cycleIdx hsupp x) then σ.1 x else σ.1⁻¹ x
  let hf1 : ∀ x, f1 (f1 x) = x := fun x => by
    by_cases hx : Even (cycleIdx hsupp x)
    · have hnx : ¬Even (cycleIdx hsupp (σ.1 x)) :=
        mt (even_cycleIdx_apply hsupp heven x).mp (not_not.mpr hx)
      simp only [f1, hx, ↓reduceIte, hnx]
      simp
    · have hnx : Even (cycleIdx hsupp (σ.1⁻¹ x)) :=
        (even_cycleIdx_inv_apply hsupp heven x).mpr hx
      simp only [f1, hx, ↓reduceIte, hnx]
      simp
  let f2 : α → α := fun x => if Even (cycleIdx hsupp x) then σ.1⁻¹ x else σ.1 x
  let hf2 : ∀ x, f2 (f2 x) = x := fun x => by
    by_cases hx : Even (cycleIdx hsupp x)
    · have hnx : ¬Even (cycleIdx hsupp (σ.1⁻¹ x)) :=
        mt (even_cycleIdx_inv_apply hsupp heven x).mp (not_not.mpr hx)
      simp only [f2, hx, ↓reduceIte, hnx]
      simp
    · have hnx : Even (cycleIdx hsupp (σ.1 x)) :=
        (even_cycleIdx_apply hsupp heven x).mpr hx
      simp only [f2, hx, ↓reduceIte, hnx]
      simp
  have hx_supp : ∀ x : α, x ∈ σ.1.support := fun x => by rw [hsupp]; exact Finset.mem_univ x
  let μ₁ : FpfInvolution α :=
    { toPerm := ⟨f1, f1, hf1, hf1⟩
      sq_eq_one := by ext x; exact hf1 x
      no_fixed := fun x => by
        by_cases hx : Even (cycleIdx hsupp x) <;> simp only [f1, hx, ↓reduceIte, Equiv.coe_fn_mk]
        · exact Equiv.Perm.mem_support.mp (hx_supp x)
        · intro h
          have hx' : σ.1 x = x := (by simpa using congrArg σ.1 h : x = σ.1 x).symm
          exact Equiv.Perm.mem_support.mp (hx_supp x) hx' }
  let μ₂ : FpfInvolution α :=
    { toPerm := ⟨f2, f2, hf2, hf2⟩
      sq_eq_one := by ext x; exact hf2 x
      no_fixed := fun x => by
        by_cases hx : Even (cycleIdx hsupp x) <;> simp only [f2, hx, ↓reduceIte, Equiv.coe_fn_mk]
        · intro h
          have hx' : σ.1 x = x := (by simpa using congrArg σ.1 h : x = σ.1 x).symm
          exact Equiv.Perm.mem_support.mp (hx_supp x) hx'
        · exact Equiv.Perm.mem_support.mp (hx_supp x) }
  (μ₁, μ₂)

omit [Fintype α] [LinearOrder α] in
private lemma fpf_conj_zpow (μ₁ μ₂ : FpfInvolution α) (k : ℤ) (x : α) :
    μ₁.toPerm (((μ₂.toPerm * μ₁.toPerm) ^ k) x) =
      ((μ₂.toPerm * μ₁.toPerm) ^ (-k)) (μ₁.toPerm x) := by
  let d := μ₂.toPerm * μ₁.toPerm
  have hd_inv : d⁻¹ = μ₁.toPerm * μ₂.toPerm := by
    simp [d, mul_inv_rev, μ₁.inv_eq, μ₂.inv_eq]
  have hstep1 : ∀ u, μ₁.toPerm (d u) = d⁻¹ (μ₁.toPerm u) := by
    intro u; simp [d, hd_inv, Equiv.Perm.mul_apply]
  have hstep_inv : ∀ u, μ₁.toPerm (d⁻¹ u) = d (μ₁.toPerm u) := by
    intro u; simp [d, hd_inv, Equiv.Perm.mul_apply, μ₁.apply_apply]
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [add_comm (n : ℤ) 1, zpow_one_add, Equiv.Perm.mul_apply, hstep1, ih]
    rw [neg_add, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
  | pred n ih =>
    rw [sub_eq_neg_add, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, hstep_inv, ih]
    have hpow2 : -(-1 + -(n : ℤ)) = 1 + (n : ℤ) := by ring
    rw [hpow2, zpow_one_add, Equiv.Perm.mul_apply]
    simp [neg_neg]

omit [Fintype α] [LinearOrder α] in
private lemma fpf_zpow_no_fixed (μ₁ μ₂ : FpfInvolution α) :
    ∀ (n : ℕ) (m : ℤ), m.natAbs ≤ n →
      ∀ u : α, μ₁.toPerm (((μ₂.toPerm * μ₁.toPerm) ^ m) u) ≠ u := by
  intro n
  induction n with
  | zero =>
    intro m hm u
    have hm0 : m = 0 := Int.natAbs_eq_zero.mp (Nat.le_zero.mp hm)
    subst hm0
    simpa using μ₁.no_fixed u
  | succ n ih =>
    intro m hm u
    let d := μ₂.toPerm * μ₁.toPerm
    have hstep1 : ∀ v, d (μ₁.toPerm v) = μ₂.toPerm v := by
      intro v; simp [d, Equiv.Perm.mul_apply, μ₁.apply_apply]
    have hstep_inv : ∀ v, d⁻¹ (μ₁.toPerm v) = μ₁.toPerm (d v) := by
      intro v; exact (fpf_conj_zpow μ₁ μ₂ 1 v).symm
    rcases (by omega : m = 0 ∨ m = 1 ∨ m = -1 ∨ 2 ≤ m ∨ m ≤ -2) with
        rfl | rfl | rfl | hm2 | hm2
    · simpa using μ₁.no_fixed u
    · simp only [zpow_one, Equiv.Perm.mul_apply]
      intro h
      have h2 : μ₂.toPerm (μ₁.toPerm u) = μ₁.toPerm u := by
        calc μ₂.toPerm (μ₁.toPerm u)
          _ = μ₁.toPerm (μ₁.toPerm (μ₂.toPerm (μ₁.toPerm u))) := by
              rw [μ₁.apply_apply]
          _ = μ₁.toPerm u := congrArg μ₁.toPerm h
      exact μ₂.no_fixed (μ₁.toPerm u) h2
    · simp only [zpow_neg_one]
      have hd_inv : d⁻¹ = μ₁.toPerm * μ₂.toPerm := by
        simp [d, mul_inv_rev, μ₁.inv_eq, μ₂.inv_eq]
      rw [hd_inv, Equiv.Perm.mul_apply, μ₁.apply_apply]
      exact μ₂.no_fixed u
    · intro h
      have hd_conj : ∀ v, d (μ₁.toPerm v) = μ₁.toPerm (d⁻¹ v) := by
        intro v
        have hfv := fpf_conj_zpow μ₁ μ₂ (-1) v
        simpa [d, zpow_neg_one] using hfv.symm
      have h' : μ₁.toPerm ((d ^ (m - 2)) (d u)) = d u := by
        have h1 : (d ^ (m - 2)) (d u) = (d ^ (m - 1)) u := by
          rw [← Equiv.Perm.mul_apply, ← zpow_add_one]; congr 2; omega
        rw [h1]
        have h2 : (d ^ (m - 1)) u = d⁻¹ ((d ^ m) u) := by
          rw [← Equiv.Perm.mul_apply, ← zpow_neg_one, ← zpow_add]; congr 2; omega
        calc μ₁.toPerm ((d ^ (m - 1)) u)
          _ = μ₁.toPerm (d⁻¹ ((d ^ m) u)) := congrArg μ₁.toPerm h2
          _ = d (μ₁.toPerm ((d ^ m) u)) := (hd_conj _).symm
          _ = d u := congrArg (⇑d) h
      have habs : (m - 2).natAbs ≤ n := by omega
      exact ih (m - 2) habs (d u) h'
    · intro h
      have h' : μ₁.toPerm ((d ^ (m + 2)) (d⁻¹ u)) = d⁻¹ u := by
        have h1 : (d ^ (m + 2)) (d⁻¹ u) = (d ^ (m + 1)) u := by
          rw [← Equiv.Perm.mul_apply, ← zpow_neg_one, ← zpow_add]; congr 2; omega
        rw [h1]
        have h2 : (d ^ (m + 1)) u = d ((d ^ m) u) := by
          rw [← Equiv.Perm.mul_apply, ← zpow_one_add]; congr 2; omega
        calc μ₁.toPerm ((d ^ (m + 1)) u)
          _ = μ₁.toPerm (d ((d ^ m) u)) := congrArg μ₁.toPerm h2
          _ = d⁻¹ (μ₁.toPerm ((d ^ m) u)) := (hstep_inv _).symm
          _ = d⁻¹ u := congrArg (⇑d⁻¹) h
      have habs : (m + 2).natAbs ≤ n := by omega
      exact ih (m + 2) habs (d⁻¹ u) h'

private def inOrbit (μ₁ μ₂ : FpfInvolution α) (x y : α) : Prop :=
  ∃ j : ℤ, y = ((μ₂.toPerm * μ₁.toPerm) ^ j) x ∨
    y = μ₁.toPerm (((μ₂.toPerm * μ₁.toPerm) ^ j) x)

omit [Fintype α] [LinearOrder α] in
private lemma inOrbit_equivalence (μ₁ μ₂ : FpfInvolution α) :
    Equivalence (inOrbit μ₁ μ₂) where
  refl x := ⟨0, Or.inl (by simp)⟩
  symm := by
    intro x y ⟨j, hj⟩
    rcases hj with rfl | rfl
    · refine ⟨-j, Or.inl ?_⟩
      rw [← Equiv.Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, Equiv.Perm.coe_one, id]
    · refine ⟨j, Or.inr ?_⟩
      rw [fpf_conj_zpow, μ₁.apply_apply, ← Equiv.Perm.mul_apply, ← zpow_add,
        neg_add_cancel, zpow_zero, Equiv.Perm.coe_one, id]
  trans := by
    intro x y z ⟨j, hj⟩ ⟨k, hk⟩
    rcases hj with rfl | rfl <;> rcases hk with rfl | rfl
    · exact ⟨k + j, Or.inl (by rw [zpow_add, Equiv.Perm.mul_apply])⟩
    · exact ⟨k + j, Or.inr (by rw [zpow_add, Equiv.Perm.mul_apply])⟩
    · refine ⟨j - k, Or.inr ?_⟩
      rw [fpf_conj_zpow, ← Equiv.Perm.mul_apply, ← zpow_add, fpf_conj_zpow]
      congr 2; ring
    · refine ⟨j - k, Or.inl ?_⟩
      rw [fpf_conj_zpow, μ₁.apply_apply, ← Equiv.Perm.mul_apply,
        ← zpow_add, sub_eq_neg_add, add_comm]

open Classical in
private noncomputable def orbitBase (μ₁ μ₂ : FpfInvolution α) (x : α) : α :=
  (Finset.univ.filter (inOrbit μ₁ μ₂ x)).min'
    ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, (inOrbit_equivalence μ₁ μ₂).refl x⟩⟩

open Classical in
private lemma orbitBase_eq_of_inOrbit (μ₁ μ₂ : FpfInvolution α) {x y : α}
    (h : inOrbit μ₁ μ₂ x y) : orbitBase μ₁ μ₂ x = orbitBase μ₁ μ₂ y := by
  simp only [orbitBase]
  congr 1
  ext z
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨(inOrbit_equivalence μ₁ μ₂).trans ((inOrbit_equivalence μ₁ μ₂).symm h),
    (inOrbit_equivalence μ₁ μ₂).trans h⟩

private def isEvenPos (μ₁ μ₂ : FpfInvolution α) (x : α) : Prop :=
  ∃ j : ℤ, x = ((μ₂.toPerm * μ₁.toPerm) ^ j) (orbitBase μ₁ μ₂ x)

private lemma isEvenPos_iff_not_oddPos (μ₁ μ₂ : FpfInvolution α) (x : α) :
    isEvenPos μ₁ μ₂ x ↔
      ¬∃ j : ℤ,
        x = μ₁.toPerm (((μ₂.toPerm * μ₁.toPerm) ^ j) (orbitBase μ₁ μ₂ x)) := by
  constructor
  · rintro ⟨j₁, h1⟩ ⟨j₂, h2⟩
    have h12 : ((μ₂.toPerm * μ₁.toPerm) ^ j₁) (orbitBase μ₁ μ₂ x) =
        μ₁.toPerm (((μ₂.toPerm * μ₁.toPerm) ^ j₂) (orbitBase μ₁ μ₂ x)) :=
      h1.symm.trans h2
    have h3 : μ₁.toPerm (((μ₂.toPerm * μ₁.toPerm) ^ (j₁ + j₂))
        (orbitBase μ₁ μ₂ x)) =
        orbitBase μ₁ μ₂ x := by
      rw [zpow_add, Equiv.Perm.mul_apply, fpf_conj_zpow, ← h12,
        ← Equiv.Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero]
      rfl
    exact fpf_zpow_no_fixed μ₁ μ₂ (j₁ + j₂).natAbs (j₁ + j₂) le_rfl
      (orbitBase μ₁ μ₂ x) h3
  · intro hnot
    have hx_in : inOrbit μ₁ μ₂ (orbitBase μ₁ μ₂ x) x := by
      classical
      have hne : (Finset.univ.filter (inOrbit μ₁ μ₂ x)).Nonempty :=
        ⟨x, Finset.mem_filter.mpr
          ⟨Finset.mem_univ x, (inOrbit_equivalence μ₁ μ₂).refl x⟩⟩
      have hm := (Finset.mem_filter.mp (Finset.min'_mem
        (Finset.univ.filter (inOrbit μ₁ μ₂ x)) hne)).2
      exact (inOrbit_equivalence μ₁ μ₂).symm hm
    rcases hx_in with ⟨j, hj | hj⟩
    · exact ⟨j, hj⟩
    · exact absurd ⟨j, hj⟩ hnot

private lemma isEvenPos_mu1 (μ₁ μ₂ : FpfInvolution α) (x : α) :
    isEvenPos μ₁ μ₂ (μ₁.toPerm x) ↔ ¬isEvenPos μ₁ μ₂ x := by
  have horb : inOrbit μ₁ μ₂ x (μ₁.toPerm x) := ⟨0, Or.inr (by simp)⟩
  have hbase : orbitBase μ₁ μ₂ (μ₁.toPerm x) = orbitBase μ₁ μ₂ x :=
    (orbitBase_eq_of_inOrbit μ₁ μ₂ horb).symm
  rw [isEvenPos_iff_not_oddPos]
  constructor
  · rintro hnot ⟨j, hx⟩
    apply hnot
    refine ⟨j, ?_⟩
    rw [hbase]
    nth_rw 1 [hx]
  · intro hnot ⟨j, hmx⟩
    apply hnot
    refine ⟨j, ?_⟩
    rw [← hbase]
    calc x = μ₁.toPerm (μ₁.toPerm x) := (μ₁.apply_apply x).symm
      _ = μ₁.toPerm (μ₁.toPerm
            (((μ₂.toPerm * μ₁.toPerm) ^ j) (orbitBase μ₁ μ₂ (μ₁.toPerm x)))) :=
        congrArg μ₁.toPerm hmx
      _ = ((μ₂.toPerm * μ₁.toPerm) ^ j) (orbitBase μ₁ μ₂ (μ₁.toPerm x)) :=
        μ₁.apply_apply _

private lemma isEvenPos_mu2 (μ₁ μ₂ : FpfInvolution α) (x : α) :
    isEvenPos μ₁ μ₂ (μ₂.toPerm x) ↔ ¬isEvenPos μ₁ μ₂ x := by
  have heq : μ₂.toPerm x = (μ₂.toPerm * μ₁.toPerm) (μ₁.toPerm x) := by
    simp [Equiv.Perm.mul_apply, μ₁.apply_apply]
  have horb : inOrbit μ₁ μ₂ (μ₁.toPerm x) (μ₂.toPerm x) :=
    ⟨1, Or.inl (by simpa using heq)⟩
  have hbase : orbitBase μ₁ μ₂ (μ₂.toPerm x) = orbitBase μ₁ μ₂ (μ₁.toPerm x) :=
    (orbitBase_eq_of_inOrbit μ₁ μ₂ horb).symm
  rw [← isEvenPos_mu1 μ₁ μ₂ x]
  constructor
  · rintro ⟨j, hj⟩
    refine ⟨j - 1, ?_⟩
    have h2 : (μ₂.toPerm * μ₁.toPerm) (μ₁.toPerm x) =
        ((μ₂.toPerm * μ₁.toPerm) ^ j) (orbitBase μ₁ μ₂ (μ₁.toPerm x)) := by
      rw [← heq]
      nth_rw 1 [hj]
      rw [hbase]
    have h3 := congrArg (⇑(μ₂.toPerm * μ₁.toPerm)⁻¹) h2
    rw [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply] at h3
    rw [← Equiv.Perm.mul_apply, ← zpow_neg_one, ← zpow_add, neg_add_eq_sub] at h3
    exact h3
  · rintro ⟨j, hj⟩
    refine ⟨j + 1, ?_⟩
    calc μ₂.toPerm x
      _ = (μ₂.toPerm * μ₁.toPerm) (μ₁.toPerm x) := heq
      _ = (μ₂.toPerm * μ₁.toPerm)
            (((μ₂.toPerm * μ₁.toPerm) ^ j) (orbitBase μ₁ μ₂ (μ₁.toPerm x))) :=
        congrArg (μ₂.toPerm * μ₁.toPerm) hj
      _ = ((μ₂.toPerm * μ₁.toPerm) ^ (j + 1)) (orbitBase μ₁ μ₂ (μ₁.toPerm x)) := by
        rw [add_comm j 1, zpow_one_add]
        rfl
      _ = ((μ₂.toPerm * μ₁.toPerm) ^ (j + 1)) (orbitBase μ₁ μ₂ (μ₂.toPerm x)) := by
        rw [hbase]

private noncomputable def fromFpfPairPerm (μ₁ μ₂ : FpfInvolution α) : Equiv.Perm α :=
  letI := Classical.propDecidable
  { toFun := fun x => if isEvenPos μ₁ μ₂ x then μ₁.toPerm x else μ₂.toPerm x
    invFun := fun x => if isEvenPos μ₁ μ₂ x then μ₂.toPerm x else μ₁.toPerm x
    left_inv := fun x => by
      by_cases hx : isEvenPos μ₁ μ₂ x <;> simp only [hx, ↓reduceIte]
      · have h1 : ¬isEvenPos μ₁ μ₂ (μ₁.toPerm x) :=
          mt (isEvenPos_mu1 μ₁ μ₂ x).mp (not_not.mpr hx)
        simp [h1, μ₁.apply_apply]
      · have h1 : isEvenPos μ₁ μ₂ (μ₂.toPerm x) := (isEvenPos_mu2 μ₁ μ₂ x).mpr hx
        simp [h1, μ₂.apply_apply]
    right_inv := fun x => by
      by_cases hx : isEvenPos μ₁ μ₂ x <;> simp only [hx, ↓reduceIte]
      · have h1 : ¬isEvenPos μ₁ μ₂ (μ₂.toPerm x) :=
          mt (isEvenPos_mu2 μ₁ μ₂ x).mp (not_not.mpr hx)
        simp [h1, μ₂.apply_apply]
      · have h1 : isEvenPos μ₁ μ₂ (μ₁.toPerm x) := (isEvenPos_mu1 μ₁ μ₂ x).mpr hx
        simp [h1, μ₁.apply_apply] }

private lemma fromFpfPairPerm_support (μ₁ μ₂ : FpfInvolution α) :
    (fromFpfPairPerm μ₁ μ₂).support = Finset.univ := by
  classical
  ext x
  simp only [Equiv.Perm.mem_support, Finset.mem_univ, iff_true, fromFpfPairPerm,
    Equiv.coe_fn_mk]
  split_ifs
  · exact μ₁.no_fixed x
  · exact μ₂.no_fixed x

private lemma fromFpfPairPerm_sq_even (μ₁ μ₂ : FpfInvolution α) {x : α}
    (hx : isEvenPos μ₁ μ₂ x) :
    ((fromFpfPairPerm μ₁ μ₂) ^ 2) x = (μ₂.toPerm * μ₁.toPerm) x := by
  classical
  have h1 : fromFpfPairPerm μ₁ μ₂ x = μ₁.toPerm x := by
    simp [fromFpfPairPerm, hx]
  have h2 : ¬isEvenPos μ₁ μ₂ (μ₁.toPerm x) :=
    mt (isEvenPos_mu1 μ₁ μ₂ x).mp (not_not.mpr hx)
  have h3 : fromFpfPairPerm μ₁ μ₂ (μ₁.toPerm x) = μ₂.toPerm (μ₁.toPerm x) := by
    simp [fromFpfPairPerm, h2]
  rw [pow_two, Equiv.Perm.mul_apply, h1, h3, Equiv.Perm.mul_apply]

private lemma fromFpfPairPerm_sameCycle_iff (μ₁ μ₂ : FpfInvolution α) (x y : α) :
    (fromFpfPairPerm μ₁ μ₂).SameCycle x y ↔ inOrbit μ₁ μ₂ x y := by
  let σ := fromFpfPairPerm μ₁ μ₂
  let d := μ₂.toPerm * μ₁.toPerm
  have hstep_in : ∀ u, inOrbit μ₁ μ₂ u (σ u) := by
    intro u
    classical
    change inOrbit μ₁ μ₂ u
      (if isEvenPos μ₁ μ₂ u then μ₁.toPerm u else μ₂.toPerm u)
    split_ifs
    · exact ⟨0, Or.inr (by simp)⟩
    · have h : μ₂.toPerm u = μ₁.toPerm (d⁻¹ u) := by
        simp [d, mul_inv_rev, μ₁.inv_eq, μ₂.inv_eq, Equiv.Perm.mul_apply, μ₁.apply_apply]
      refine ⟨-1, Or.inr ?_⟩
      change μ₂.toPerm u = μ₁.toPerm ((d ^ (-1 : ℤ)) u)
      rw [zpow_neg_one]
      exact h
  have hzpow_in : ∀ (k : ℤ) u, inOrbit μ₁ μ₂ u ((σ ^ k) u) := by
    intro k
    induction k using Int.induction_on with
    | zero => intro u; exact (inOrbit_equivalence μ₁ μ₂).refl u
    | succ n ih =>
      intro u
      rw [add_comm (n : ℤ) 1, zpow_one_add, Equiv.Perm.mul_apply]
      exact (inOrbit_equivalence μ₁ μ₂).trans (ih u) (hstep_in _)
    | pred n ih =>
      intro u
      rw [sub_eq_neg_add, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
      have hinv :
          inOrbit μ₁ μ₂ (σ⁻¹ ((σ ^ (-(n : ℤ))) u)) ((σ ^ (-(n : ℤ))) u) := by
        simpa using hstep_in (σ⁻¹ ((σ ^ (-(n : ℤ))) u))
      exact (inOrbit_equivalence μ₁ μ₂).trans (ih u)
        ((inOrbit_equivalence μ₁ μ₂).symm hinv)
  constructor
  · rintro ⟨k, rfl⟩
    exact hzpow_in k x
  · intro hxy
    have hbase : orbitBase μ₁ μ₂ x = orbitBase μ₁ μ₂ y :=
      orbitBase_eq_of_inOrbit μ₁ μ₂ hxy
    have hfrom_base : ∀ z, σ.SameCycle (orbitBase μ₁ μ₂ z) z := by
      intro z
      have hz_in : inOrbit μ₁ μ₂ (orbitBase μ₁ μ₂ z) z := by
        classical
        have hne : (Finset.univ.filter (inOrbit μ₁ μ₂ z)).Nonempty :=
          ⟨z, Finset.mem_filter.mpr
            ⟨Finset.mem_univ z, (inOrbit_equivalence μ₁ μ₂).refl z⟩⟩
        have hm := (Finset.mem_filter.mp (Finset.min'_mem
          (Finset.univ.filter (inOrbit μ₁ μ₂ z)) hne)).2
        exact (inOrbit_equivalence μ₁ μ₂).symm hm
      have horb_idem : ∀ w,
          orbitBase μ₁ μ₂ (orbitBase μ₁ μ₂ w) = orbitBase μ₁ μ₂ w := fun w => by
        classical
        have hne : (Finset.univ.filter (inOrbit μ₁ μ₂ w)).Nonempty :=
          ⟨w, Finset.mem_filter.mpr
            ⟨Finset.mem_univ w, (inOrbit_equivalence μ₁ μ₂).refl w⟩⟩
        have hw := (Finset.mem_filter.mp (Finset.min'_mem
          (Finset.univ.filter (inOrbit μ₁ μ₂ w)) hne)).2
        exact (orbitBase_eq_of_inOrbit μ₁ μ₂ hw).symm
      have hd_zpow_even :
          ∀ (j : ℤ) w, isEvenPos μ₁ μ₂ w → isEvenPos μ₁ μ₂ ((d ^ j) w) := by
        rintro j w ⟨k, hk⟩
        refine ⟨j + k, ?_⟩
        rw [← orbitBase_eq_of_inOrbit μ₁ μ₂ (x := w) ⟨j, Or.inl rfl⟩]
        conv_lhs => rw [hk]
        rw [← Equiv.Perm.mul_apply, ← zpow_add]
      have hdz : ∀ (k : ℤ) u, isEvenPos μ₁ μ₂ u → (d ^ k) u = (σ ^ (2 * k)) u := by
        intro k
        induction k using Int.induction_on with
        | zero => intro u _; simp
        | succ n ih =>
          intro u hu
          have hdn : isEvenPos μ₁ μ₂ ((d ^ (n : ℤ)) u) := hd_zpow_even n u hu
          rw [add_comm (n : ℤ) 1, zpow_one_add, Equiv.Perm.mul_apply, ih u hu,
            ← fromFpfPairPerm_sq_even μ₁ μ₂ (ih u hu ▸ hdn)]
          rw [mul_add, mul_one, zpow_add, Equiv.Perm.mul_apply]
          simp [σ, zpow_ofNat]
        | pred n ih =>
          intro u hu
          have hstep : d⁻¹ ((σ ^ (2 * -(n : ℤ))) u) = (σ ^ (2 * (-(n : ℤ) - 1))) u := by
            have hdn : isEvenPos μ₁ μ₂ ((d ^ (-(n : ℤ))) u) :=
              hd_zpow_even (-(n : ℤ)) u hu
            have hdn1 : isEvenPos μ₁ μ₂ (d⁻¹ ((d ^ (-(n : ℤ))) u)) := by
              simpa [zpow_neg_one] using hd_zpow_even (-1) ((d ^ (-(n : ℤ))) u) hdn
            have hsq := fromFpfPairPerm_sq_even μ₁ μ₂ hdn1
            have hsq' : (σ ^ 2) (d⁻¹ ((d ^ (-(n : ℤ))) u)) = (d ^ (-(n : ℤ))) u := by
              rw [hsq]; simp [d]
            have hinv2 := congrArg (σ ^ (-2 : ℤ)) hsq'
            have h0 : (-2 : ℤ) + (2 : ℕ) = 0 := by norm_num
            rw [← Equiv.Perm.mul_apply, ← zpow_natCast, ← zpow_add, h0, zpow_zero] at hinv2
            change d⁻¹ ((d ^ (-(n : ℤ))) u) = (σ ^ (-2 : ℤ)) ((d ^ (-(n : ℤ))) u) at hinv2
            rw [← ih u hu, hinv2, ih u hu, ← Equiv.Perm.mul_apply, ← zpow_add]
            congr 2; ring
          rw [sub_eq_neg_add, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, ih u hu, hstep]
          congr 2; ring
      have hb_even : isEvenPos μ₁ μ₂ (orbitBase μ₁ μ₂ z) := ⟨0, by simp [horb_idem]⟩
      rcases hz_in with ⟨j, hz_eq | hz_eq⟩
      · exact ⟨2 * j, by rw [← hdz j _ hb_even, ← hz_eq]⟩
      · have h1 : σ (((d ^ j) (orbitBase μ₁ μ₂ z))) =
            μ₁.toPerm (((d ^ j) (orbitBase μ₁ μ₂ z))) := by
          classical
          have hdj_even : isEvenPos μ₁ μ₂ ((d ^ j) (orbitBase μ₁ μ₂ z)) :=
            hd_zpow_even j (orbitBase μ₁ μ₂ z) hb_even
          simp [σ, fromFpfPairPerm, hdj_even]
        exact ⟨2 * j + 1, by
          rw [add_comm (2 * j) 1, zpow_one_add, Equiv.Perm.mul_apply,
            ← hdz j (orbitBase μ₁ μ₂ z) hb_even, h1, ← hz_eq]⟩
    exact (hfrom_base x).symm.trans (hbase ▸ hfrom_base y)

private lemma fromFpfPairPerm_even_cycles (μ₁ μ₂ : FpfInvolution α) (x : α) :
    Even (((fromFpfPairPerm μ₁ μ₂).cycleOf x).support.card) := by
  classical
  let σ := fromFpfPairPerm μ₁ μ₂
  have hsupp : σ.support = Finset.univ := fromFpfPairPerm_support μ₁ μ₂
  let S := (σ.cycleOf x).support
  let S_even := S.filter (fun y => isEvenPos μ₁ μ₂ y)
  let S_odd := S.filter (fun y => ¬isEvenPos μ₁ μ₂ y)
  have hcard : S.card = S_even.card + S_odd.card := by
    simp only [S_even, S_odd, Finset.card_filter]
    rw [← Finset.sum_add_distrib]
    have h1 : ∀ y, ((if isEvenPos μ₁ μ₂ y then 1 else 0) +
        if ¬isEvenPos μ₁ μ₂ y then 1 else 0) = 1 := fun y => by split_ifs <;> rfl
    simp_rw [h1, Finset.sum_const, smul_eq_mul, mul_one]
  have hbij : S_even.card = S_odd.card := by
    refine Finset.card_bij (fun y _ => μ₁.toPerm y) ?_ ?_ ?_
    · intro y hy
      rw [Finset.mem_filter] at hy ⊢
      refine ⟨?_, mt (isEvenPos_mu1 μ₁ μ₂ y).mp (not_not.mpr hy.2)⟩
      rw [mem_cycleOf_support_iff hsupp] at hy ⊢
      exact hy.1.trans ((fromFpfPairPerm_sameCycle_iff μ₁ μ₂ y (μ₁.toPerm y)).mpr
        ⟨0, Or.inr (by simp)⟩)
    · intro y₁ _ y₂ _ h
      exact μ₁.toPerm.injective h
    · intro z hz
      rw [Finset.mem_filter] at hz
      refine ⟨μ₁.toPerm z, Finset.mem_filter.mpr ⟨?_, ?_⟩, μ₁.apply_apply z⟩
      · rw [mem_cycleOf_support_iff hsupp] at hz ⊢
        exact hz.1.trans ((fromFpfPairPerm_sameCycle_iff μ₁ μ₂ z (μ₁.toPerm z)).mpr
          ⟨0, Or.inr (by simp)⟩)
      · exact (isEvenPos_mu1 μ₁ μ₂ z).mpr hz.2
  rw [hcard, hbij, ← two_mul]
  exact even_two_mul _

private noncomputable def fromFpfPair (p : FpfInvolution α × FpfInvolution α) :
    EvenCyclePerm α :=
  ⟨fromFpfPairPerm p.1 p.2, fromFpfPairPerm_support p.1 p.2,
    fromFpfPairPerm_even_cycles p.1 p.2⟩

private lemma even_cycleIdx_fromFpfPair (μ₁ μ₂ : FpfInvolution α) (x : α) :
    Even (cycleIdx (fromFpfPairPerm_support μ₁ μ₂) x) ↔ isEvenPos μ₁ μ₂ x := by
  let σ := fromFpfPairPerm μ₁ μ₂
  have hsupp := fromFpfPairPerm_support μ₁ μ₂
  have heven := fromFpfPairPerm_even_cycles μ₁ μ₂
  have hmin : ∀ z, cycleMin hsupp z = orbitBase μ₁ μ₂ z := by
    intro z
    classical
    simp only [cycleMin, orbitBase]
    congr 1
    ext y
    rw [mem_cycleOf_support_iff hsupp, Finset.mem_filter, fromFpfPairPerm_sameCycle_iff]
    simp
  have hind : ∀ n : ℕ, ∀ y : α, cycleIdx hsupp y = n →
      (Even n ↔ isEvenPos μ₁ μ₂ y) := by
    intro n
    induction n with
    | zero =>
      intro y hy
      have hy_min : y = cycleMin hsupp y := by
        simpa [hy] using (cycleIdx_spec hsupp y).symm
      have horb_idem :
          orbitBase μ₁ μ₂ (orbitBase μ₁ μ₂ y) = orbitBase μ₁ μ₂ y := by
        classical
        have hne : (Finset.univ.filter (inOrbit μ₁ μ₂ y)).Nonempty :=
          ⟨y, Finset.mem_filter.mpr
            ⟨Finset.mem_univ y, (inOrbit_equivalence μ₁ μ₂).refl y⟩⟩
        have hy_mem := (Finset.mem_filter.mp (Finset.min'_mem
          (Finset.univ.filter (inOrbit μ₁ μ₂ y)) hne)).2
        exact (orbitBase_eq_of_inOrbit μ₁ μ₂ hy_mem).symm
      rw [hy_min, hmin y]
      exact ⟨fun _ => ⟨0, by simp [horb_idem]⟩, fun _ => Even.zero⟩
    | succ n ih =>
      intro y hy
      let y_prev := σ⁻¹ y
      have hsc : σ.SameCycle y_prev y := ⟨1, by simp [y_prev]⟩
      have hcard : (σ.cycleOf y_prev).support.card = (σ.cycleOf y).support.card :=
        by rw [hsc.cycleOf_eq]
      have hmin_prev : cycleMin hsupp y_prev = cycleMin hsupp y :=
        cycleMin_eq_of_sameCycle hsupp hsc
      have hlt_y := cycleIdx_lt hsupp y
      change cycleIdx hsupp y < (σ.cycleOf y).support.card at hlt_y
      have hn_lt : n < (σ.cycleOf y_prev).support.card := by omega
      have hpow : (σ ^ n) (cycleMin hsupp y_prev) = y_prev := by
        have h1 : σ ((σ ^ n) (cycleMin hsupp y)) = y := by
          rw [← Equiv.Perm.mul_apply, ← pow_succ', ← hy, cycleIdx_spec]
        rw [hmin_prev]
        exact Equiv.Perm.eq_inv_iff_eq.mpr h1
      have hprev_idx : cycleIdx hsupp y_prev = n :=
        (cycleIdx_eq_of_lt hsupp hn_lt hpow).symm
      have ih_prev := ih y_prev hprev_idx
      have hy_eq : y = σ y_prev := by simp [y_prev]
      have hflip_idx : Even (cycleIdx hsupp y) ↔ ¬Even (cycleIdx hsupp y_prev) := by
        rw [hy_eq]
        exact even_cycleIdx_apply hsupp heven y_prev
      have hflip_pos : isEvenPos μ₁ μ₂ y ↔ ¬isEvenPos μ₁ μ₂ y_prev := by
        classical
        rw [hy_eq]
        change isEvenPos μ₁ μ₂
          (if isEvenPos μ₁ μ₂ y_prev then μ₁.toPerm y_prev else μ₂.toPerm y_prev) ↔ _
        split_ifs with hp
        · simp [isEvenPos_mu1, hp]
        · simp [isEvenPos_mu2, hp]
      rw [← hy, hflip_idx, hflip_pos, hprev_idx, ih_prev]
  exact hind (cycleIdx hsupp x) x rfl

open Classical in
private noncomputable def evenCycleEquivFpfPair :
    EvenCyclePerm α ≃ FpfInvolution α × FpfInvolution α where
  toFun := toFpfPair
  invFun := fromFpfPair
  left_inv σ := by
    let p := toFpfPair σ
    let μ₁ := p.1
    let μ₂ := p.2
    let hsupp := σ.2.1
    let heven := σ.2.2
    have hstep_sc :
        ∀ u, σ.1.SameCycle u (μ₁.toPerm u) ∧ σ.1.SameCycle u (μ₂.toPerm u) := by
      intro u
      constructor
      · change σ.1.SameCycle u (if Even (cycleIdx hsupp u) then σ.1 u else σ.1⁻¹ u)
        split_ifs
        · exact ⟨1, by simp⟩
        · exact ⟨-1, by simp⟩
      · change σ.1.SameCycle u (if Even (cycleIdx hsupp u) then σ.1⁻¹ u else σ.1 u)
        split_ifs
        · exact ⟨-1, by simp⟩
        · exact ⟨1, by simp⟩
    have horb_eq : ∀ x y, inOrbit μ₁ μ₂ x y ↔ σ.1.SameCycle x y := by
      intro x y
      constructor
      · rintro ⟨j, rfl | rfl⟩
        · induction j using Int.induction_on with
          | zero => simp; rfl
          | succ n ih =>
            rw [add_comm (n : ℤ) 1, zpow_one_add, Equiv.Perm.mul_apply]
            exact ih.trans ((hstep_sc _).1.trans (hstep_sc _).2)
          | pred n ih =>
            rw [sub_eq_neg_add, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
            have hd_inv : (μ₂.toPerm * μ₁.toPerm)⁻¹ = μ₁.toPerm * μ₂.toPerm := by
              simp [mul_inv_rev, μ₁.inv_eq, μ₂.inv_eq]
            rw [hd_inv, Equiv.Perm.mul_apply]
            exact ih.trans ((hstep_sc _).2.trans (hstep_sc _).1)
        · have h1 : σ.1.SameCycle x (((μ₂.toPerm * μ₁.toPerm) ^ j) x) := by
            induction j using Int.induction_on with
            | zero => simp; rfl
            | succ n ih =>
              rw [add_comm (n : ℤ) 1, zpow_one_add, Equiv.Perm.mul_apply]
              exact ih.trans ((hstep_sc _).1.trans (hstep_sc _).2)
            | pred n ih =>
              rw [sub_eq_neg_add, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
              have hd_inv : (μ₂.toPerm * μ₁.toPerm)⁻¹ = μ₁.toPerm * μ₂.toPerm := by
                simp [mul_inv_rev, μ₁.inv_eq, μ₂.inv_eq]
              rw [hd_inv, Equiv.Perm.mul_apply]
              exact ih.trans ((hstep_sc _).2.trans (hstep_sc _).1)
          exact h1.trans (hstep_sc _).1
      · rintro ⟨k, rfl⟩
        have hstep_in : ∀ u, inOrbit μ₁ μ₂ u (σ.1 u) := by
          intro u
          by_cases hu : Even (cycleIdx hsupp u)
          · have hmu : μ₁.toPerm u = σ.1 u := by simp [μ₁, p, toFpfPair, hu]
            exact hmu ▸ ⟨0, Or.inr (by simp)⟩
          · have hmu : μ₂.toPerm u = σ.1 u := by simp [μ₂, p, toFpfPair, hu]
            have hd_inv : μ₂.toPerm u = μ₁.toPerm ((μ₂.toPerm * μ₁.toPerm)⁻¹ u) := by
              simp [mul_inv_rev, μ₁.inv_eq, μ₂.inv_eq,
                Equiv.Perm.mul_apply, μ₁.apply_apply]
            rw [← hmu, hd_inv]
            exact ⟨-1, Or.inr (by simp)⟩
        induction k using Int.induction_on with
        | zero => exact (inOrbit_equivalence μ₁ μ₂).refl x
        | succ n ih =>
          rw [add_comm (n : ℤ) 1, zpow_one_add, Equiv.Perm.mul_apply]
          exact (inOrbit_equivalence μ₁ μ₂).trans ih (hstep_in _)
        | pred n ih =>
          rw [sub_eq_neg_add, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
          have hinv : inOrbit μ₁ μ₂
              (σ.1⁻¹ ((σ.1 ^ (-(n : ℤ))) x)) ((σ.1 ^ (-(n : ℤ))) x) := by
            simpa using hstep_in (σ.1⁻¹ ((σ.1 ^ (-(n : ℤ))) x))
          exact (inOrbit_equivalence μ₁ μ₂).trans ih
            ((inOrbit_equivalence μ₁ μ₂).symm hinv)
    have hbase_eq : ∀ x, orbitBase μ₁ μ₂ x = cycleMin hsupp x := by
      intro x
      classical
      simp only [orbitBase, cycleMin]
      congr 1
      ext y
      rw [Finset.mem_filter, mem_cycleOf_support_iff hsupp, horb_eq]
      simp
    have hpos_iff : ∀ x, isEvenPos μ₁ μ₂ x ↔ Even (cycleIdx hsupp x) := by
      intro x
      have hd_even : ∀ (j : ℤ) u, Even (cycleIdx hsupp u) →
          Even (cycleIdx hsupp (((μ₂.toPerm * μ₁.toPerm) ^ j) u)) := by
        have hd1 : ∀ u, Even (cycleIdx hsupp u) →
            Even (cycleIdx hsupp ((μ₂.toPerm * μ₁.toPerm) u)) := by
          intro u hu
          have h1 : μ₁.toPerm u = σ.1 u := by simp [μ₁, p, toFpfPair, hu]
          have hnot : ¬Even (cycleIdx hsupp (σ.1 u)) :=
            mt (even_cycleIdx_apply hsupp heven u).mp (not_not.mpr hu)
          have h2 : μ₂.toPerm (σ.1 u) = σ.1 (σ.1 u) := by simp [μ₂, p, toFpfPair, hnot]
          rw [Equiv.Perm.mul_apply, h1, h2, even_cycleIdx_apply hsupp heven,
            even_cycleIdx_apply hsupp heven]
          simpa using hu
        have hd_neg1 : ∀ u, Even (cycleIdx hsupp u) →
            Even (cycleIdx hsupp ((μ₂.toPerm * μ₁.toPerm)⁻¹ u)) := by
          intro u hu
          have h1 : (μ₂.toPerm * μ₁.toPerm) ((μ₂.toPerm * μ₁.toPerm)⁻¹ u) = u := by
            simp
          -- If ¬ Even (cycleIdx (d⁻¹ u)), then μ₁ (d⁻¹ u) = σ⁻¹ (d⁻¹ u)
          have hmu2 : μ₂.toPerm u = σ.1⁻¹ u := by simp [μ₂, p, toFpfPair, hu]
          have hnot : ¬Even (cycleIdx hsupp (σ.1⁻¹ u)) := by
            rw [even_cycleIdx_inv_apply hsupp heven u]; exact not_not.mpr hu
          have hmu1 : μ₁.toPerm (σ.1⁻¹ u) = σ.1⁻¹ (σ.1⁻¹ u) := by
            change (if Even (cycleIdx hsupp (σ.1⁻¹ u))
              then σ.1 (σ.1⁻¹ u) else σ.1⁻¹ (σ.1⁻¹ u)) =
              σ.1⁻¹ (σ.1⁻¹ u)
            rw [if_neg hnot]
          have hd_inv : (μ₂.toPerm * μ₁.toPerm)⁻¹ u = μ₁.toPerm (μ₂.toPerm u) := by
            simp [mul_inv_rev, μ₁.inv_eq, μ₂.inv_eq, Equiv.Perm.mul_apply]
          rw [hd_inv, hmu2, hmu1, even_cycleIdx_inv_apply hsupp heven,
            even_cycleIdx_inv_apply hsupp heven]
          simpa using hu
        intro j
        induction j using Int.induction_on with
        | zero => intro u hu; simpa using hu
        | succ n ih =>
          intro u hu
          rw [add_comm (n : ℤ) 1, zpow_one_add, Equiv.Perm.mul_apply]
          exact hd1 _ (ih u hu)
        | pred n ih =>
          intro u hu
          rw [sub_eq_neg_add, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
          exact hd_neg1 _ (ih u hu)
      have hb_even : Even (cycleIdx hsupp (cycleMin hsupp x)) := by
        have hpos : 0 < (σ.1.cycleOf (cycleMin hsupp x)).support.card := by
          exact Finset.card_pos.mpr ⟨cycleMin hsupp x,
            (mem_cycleOf_support_iff hsupp).mpr (Equiv.Perm.SameCycle.refl _ _)⟩
        have hcm : (σ.1 ^ 0) (cycleMin hsupp (cycleMin hsupp x)) = cycleMin hsupp x := by
          simp only [pow_zero, Equiv.Perm.coe_one, id_eq]
          exact cycleMin_eq_of_sameCycle hsupp (cycleMin_sameCycle hsupp x)
        have h0 : cycleIdx hsupp (cycleMin hsupp x) = 0 :=
          (cycleIdx_eq_of_lt hsupp hpos hcm).symm
        rw [h0]
        exact Even.zero
      constructor
      · rintro ⟨j, hj⟩
        rw [hj, hbase_eq]
        exact hd_even j (cycleMin hsupp x) hb_even
      · intro hx
        by_contra hnot
        rw [isEvenPos_iff_not_oddPos, not_not] at hnot
        obtain ⟨j, hj⟩ := hnot
        have hdj_even : Even (cycleIdx hsupp
            (((μ₂.toPerm * μ₁.toPerm) ^ j) (orbitBase μ₁ μ₂ x))) := by
          rw [hbase_eq]
          exact hd_even j (cycleMin hsupp x) hb_even
        have hmu1 : μ₁.toPerm (((μ₂.toPerm * μ₁.toPerm) ^ j) (orbitBase μ₁ μ₂ x)) =
            σ.1 (((μ₂.toPerm * μ₁.toPerm) ^ j) (orbitBase μ₁ μ₂ x)) := by
          change (if Even (cycleIdx hsupp _) then σ.1 _ else σ.1⁻¹ _) = σ.1 _
          rw [if_pos hdj_even]
        rw [hj, hmu1, even_cycleIdx_apply hsupp heven] at hx
        exact hx hdj_even
    ext x
    classical
    change (if isEvenPos μ₁ μ₂ x then μ₁.toPerm x else μ₂.toPerm x) = σ.1 x
    rw [hpos_iff x]
    by_cases hx : Even (cycleIdx hsupp x)
    · simp [hx, μ₁, p, toFpfPair]
    · simp [hx, μ₂, p, toFpfPair]
  right_inv p := by
    rcases p with ⟨μ₁, μ₂⟩
    ext x
    · dsimp [toFpfPair, fromFpfPair]
      rw [if_congr (even_cycleIdx_fromFpfPair μ₁ μ₂ x) rfl rfl]
      by_cases hx : isEvenPos μ₁ μ₂ x
      · simp [hx, fromFpfPairPerm]
      · simp [hx, fromFpfPairPerm]
    · dsimp [toFpfPair, fromFpfPair]
      rw [if_congr (even_cycleIdx_fromFpfPair μ₁ μ₂ x) rfl rfl]
      by_cases hx : isEvenPos μ₁ μ₂ x
      · simp [hx, fromFpfPairPerm]
      · simp [hx, fromFpfPairPerm]

/-- For a skew-symmetric matrix `A`, `(pfaffian A) ^ 2 = A.det`. -/
theorem pfaffian_sq_eq_det {R : Type*} [CommRing R] {A : Matrix α α R}
    (hdiag : ∀ i, A i i = 0) (hskew : ∀ i j, A i j = -A j i) :
    (pfaffian A) ^ 2 = A.det := by
  classical
  rw [pfaffian, sq, Finset.sum_mul_sum, det_eq_sum_evenCycle hdiag hskew]
  have hsum_even :
      (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm α =>
          σ.support = Finset.univ ∧ ∀ x, Even (σ.cycleOf x).support.card),
        Equiv.Perm.sign σ • ∏ x : α, A x (σ x)) =
      ∑ σ : EvenCyclePerm α, Equiv.Perm.sign σ.1 • ∏ x : α, A x (σ.1 x) := by
    refine Finset.sum_bij
      (fun σ hσ => (⟨σ, (Finset.mem_filter.mp hσ).2⟩ : EvenCyclePerm α))
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun σ _ => ⟨σ.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.2⟩, rfl⟩)
      (fun _ _ => rfl)
  rw [hsum_even, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv evenCycleEquivFpfPair.symm
      (fun p : FpfInvolution α × FpfInvolution α =>
        (p.1.sign • ∏ q ∈ p.1.pairs, A q.1 q.2) *
          (p.2.sign • ∏ q ∈ p.2.pairs, A q.1 q.2))
      (fun σ : EvenCyclePerm α => Equiv.Perm.sign σ.1 • ∏ x : α, A x (σ.1 x)) ?_
  rintro ⟨μ₁, μ₂⟩
  change (μ₁.sign • ∏ q ∈ μ₁.pairs, A q.1 q.2) *
      (μ₂.sign • ∏ q ∈ μ₂.pairs, A q.1 q.2) =
    Equiv.Perm.sign (fromFpfPairPerm μ₁ μ₂) •
      ∏ x : α, A x (fromFpfPairPerm μ₁ μ₂ x)
  let σ := fromFpfPairPerm μ₁ μ₂
  let evenHalf : Finset α := Finset.univ.filter (fun x => isEvenPos μ₁ μ₂ x)
  let oddHalf : Finset α := Finset.univ.filter (fun x => ¬isEvenPos μ₁ μ₂ x)
  have hhalf_card : evenHalf.card = oddHalf.card := by
    refine Finset.card_bij (fun x _ => μ₁.toPerm x) ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter] at hx ⊢
      exact ⟨Finset.mem_univ _, mt (isEvenPos_mu1 μ₁ μ₂ x).mp (not_not.mpr hx.2)⟩
    · intro x₁ _ x₂ _ h; exact μ₁.toPerm.injective h
    · intro y hy
      rw [Finset.mem_filter] at hy
      exact ⟨μ₁.toPerm y, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (isEvenPos_mu1 μ₁ μ₂ y).mpr hy.2⟩, μ₁.apply_apply y⟩
  have hcard_univ : Fintype.card α = 2 * evenHalf.card := by
    have hsum : evenHalf.card + oddHalf.card = Fintype.card α := by
      simp only [evenHalf, oddHalf, Finset.card_filter]
      rw [← Finset.sum_add_distrib]
      have h1 : ∀ x, ((if isEvenPos μ₁ μ₂ x then 1 else 0) +
          if ¬isEvenPos μ₁ μ₂ x then 1 else 0) = 1 := fun x => by split_ifs <;> rfl
      simp_rw [h1, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
    omega
  let m := evenHalf.card
  let hev : evenHalf ≃ Fin m := evenHalf.equivFin
  let e₁ : Fin m × Fin 2 ≃ α :=
    { toFun := fun ⟨k, j⟩ => if j = 0 then (hev.symm k).1 else μ₁.toPerm (hev.symm k).1
      invFun := fun x =>
        if hx : x ∈ evenHalf then (hev ⟨x, hx⟩, 0)
        else
          have hmx : μ₁.toPerm x ∈ evenHalf := by
            rw [Finset.mem_filter] at hx ⊢
            have hnot : ¬isEvenPos μ₁ μ₂ x := fun h => hx ⟨Finset.mem_univ x, h⟩
            exact ⟨Finset.mem_univ _, (isEvenPos_mu1 μ₁ μ₂ x).mpr hnot⟩
          (hev ⟨μ₁.toPerm x, hmx⟩, 1)
      left_inv := by
        rintro ⟨k, j⟩
        fin_cases j
        · have hk : (hev.symm k).1 ∈ evenHalf := (hev.symm k).2
          simp [hk]
        · have hk : μ₁.toPerm (hev.symm k).1 ∉ evenHalf := by
            rw [Finset.mem_filter, not_and]
            intro _
            exact mt (isEvenPos_mu1 μ₁ μ₂ (hev.symm k).1).mp
              (not_not.mpr (Finset.mem_filter.mp (hev.symm k).2).2)
          simp [hk, μ₁.apply_apply]
      right_inv := by
        intro x
        by_cases hx : x ∈ evenHalf <;> simp [hx, μ₁.apply_apply] }
  let e₂ : Fin m × Fin 2 ≃ α := e₁.trans σ
  have he1_pair : ∀ k, μ₁.toPerm (e₁ (k, 0)) = e₁ (k, 1) := fun k => rfl
  have he2_pair : ∀ k, μ₂.toPerm (e₂ (k, 0)) = e₂ (k, 1) := by
    intro k
    have hk0 : e₁ (k, 0) ∈ evenHalf := (hev.symm k).2
    have hpos0 : isEvenPos μ₁ μ₂ (e₁ (k, 0)) := (Finset.mem_filter.mp hk0).2
    have hσ0 : σ (e₁ (k, 0)) = μ₁.toPerm (e₁ (k, 0)) := by
      simp [σ, fromFpfPairPerm, hpos0]
    have hpos1 : ¬isEvenPos μ₁ μ₂ (e₁ (k, 1)) := by
      change ¬isEvenPos μ₁ μ₂ (μ₁.toPerm (e₁ (k, 0)))
      exact mt (isEvenPos_mu1 μ₁ μ₂ (e₁ (k, 0))).mp (not_not.mpr hpos0)
    have hσ1 : σ (e₁ (k, 1)) = μ₂.toPerm (e₁ (k, 1)) := by
      simp [σ, fromFpfPairPerm, hpos1]
    simp only [e₂, Equiv.trans_apply]
    change μ₂.toPerm (σ (e₁ (k, 0))) = σ (e₁ (k, 1))
    rw [hσ0, hσ1]
    rfl
  have hm1 : m = μ₁.pairs.card := by
    have := μ₁.card_eq_two_mul_pairs
    omega
  have hm2 : m = μ₂.pairs.card := by
    have := μ₂.card_eq_two_mul_pairs
    omega
  have hterm1 := pfaffian_term_eq_of_equiv hskew μ₁ m hcard_univ e₁ he1_pair
  have hterm2 := pfaffian_term_eq_of_equiv hskew μ₂ m hcard_univ e₂ he2_pair
  rw [← hterm1, ← hterm2, smul_mul_smul_comm]
  have hsign_prod :
      Equiv.Perm.sign ((stdEquiv α m hcard_univ).symm.trans e₁) *
        Equiv.Perm.sign ((stdEquiv α m hcard_univ).symm.trans e₂) =
          Equiv.Perm.sign σ := by
    let π₁ : Equiv.Perm α := (stdEquiv α m hcard_univ).symm.trans e₁
    let π₂ : Equiv.Perm α := (stdEquiv α m hcard_univ).symm.trans e₂
    have hmul : π₂ = σ * π₁ := rfl
    have hsq1 : Equiv.Perm.sign π₁ * Equiv.Perm.sign π₁ = 1 := by
      cases Int.units_eq_one_or (Equiv.Perm.sign π₁) with
      | inl h => simp [h]
      | inr h => simp [h]
    change Equiv.Perm.sign π₁ * Equiv.Perm.sign π₂ = Equiv.Perm.sign σ
    rw [hmul, map_mul, mul_left_comm, hsq1, mul_one]
  have hprod_eq :
      (∏ k : Fin m, A (e₁ (k, 0)) (e₁ (k, 1))) *
        (∏ k : Fin m, A (e₂ (k, 0)) (e₂ (k, 1))) =
          ∏ x : α, A x (σ x) := by
    have h1 : ∀ k : Fin m,
        A (e₁ (k, 0)) (e₁ (k, 1)) = A (e₁ (k, 0)) (σ (e₁ (k, 0))) := by
      intro k
      have hk0 : e₁ (k, 0) ∈ evenHalf := (hev.symm k).2
      have hpos0 : isEvenPos μ₁ μ₂ (e₁ (k, 0)) := (Finset.mem_filter.mp hk0).2
      have hσ0 : σ (e₁ (k, 0)) = μ₁.toPerm (e₁ (k, 0)) := by
        simp [σ, fromFpfPairPerm, hpos0]
      rw [hσ0]
      rfl
    have h2 : ∀ k : Fin m,
        A (e₂ (k, 0)) (e₂ (k, 1)) = A (e₁ (k, 1)) (σ (e₁ (k, 1))) := by
      intro k
      have hk0 : e₁ (k, 0) ∈ evenHalf := (hev.symm k).2
      have hpos0 : isEvenPos μ₁ μ₂ (e₁ (k, 0)) := (Finset.mem_filter.mp hk0).2
      have hσ0 : σ (e₁ (k, 0)) = μ₁.toPerm (e₁ (k, 0)) := by
        simp [σ, fromFpfPairPerm, hpos0]
      simp only [e₂, Equiv.trans_apply]
      rw [hσ0]
      rfl
    simp_rw [h1, h2]
    have hpair : (∏ k : Fin m, A (e₁ (k, 0)) (σ (e₁ (k, 0)))) *
        (∏ k : Fin m, A (e₁ (k, 1)) (σ (e₁ (k, 1)))) =
        ∏ p : Fin m × Fin 2, A (e₁ p) (σ (e₁ p)) := by
      rw [Fintype.prod_prod_type]
      simp_rw [Fin.prod_univ_two]
      rw [Finset.prod_mul_distrib]
    rw [hpair]
    exact Fintype.prod_equiv e₁ (fun p => A (e₁ p) (σ (e₁ p)))
      (fun x => A x (σ x)) (fun _ => rfl)
  rw [hsign_prod, hprod_eq]

lemma RingHom.map_pfaffian {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (A : Matrix α α R) :
    f (pfaffian A) = pfaffian (A.map f) := by
  simp only [pfaffian, Units.smul_def, zsmul_eq_mul, map_sum, map_mul, map_intCast, map_prod,
    Matrix.map_apply]

/-- For a skew-symmetric matrix `J0 : Matrix α α ℚ` with `J0 * J0 = -1`,
`pfaffian J0 = 1 ∨ pfaffian J0 = -1`. -/
theorem pfaffian_J0 {J0 : Matrix α α ℚ} (hdiag : ∀ i, J0 i i = 0)
    (hskew : ∀ i j, J0 i j = -J0 j i) (hsq : J0 * J0 = -1)
    (heven : Even (Fintype.card α)) :
    pfaffian J0 = 1 ∨ pfaffian J0 = -1 := by
  have hdet_sq : (J0.det) ^ 2 = 1 := by
    calc (J0.det) ^ 2 = J0.det * J0.det := sq _
      _ = (J0 * J0).det := (Matrix.det_mul J0 J0).symm
      _ = (-1 : Matrix α α ℚ).det := by rw [hsq]
      _ = (-1 : ℚ) ^ Fintype.card α * (1 : Matrix α α ℚ).det := Matrix.det_neg 1
      _ = 1 := by rw [Matrix.det_one, mul_one, heven.neg_one_pow]
  have hpf4 : (pfaffian J0) ^ 4 = 1 := by
    calc (pfaffian J0) ^ 4 = ((pfaffian J0) ^ 2) ^ 2 := by ring
      _ = (J0.det) ^ 2 := by rw [pfaffian_sq_eq_det hdiag hskew]
      _ = 1 := hdet_sq
  have hpf2 : (pfaffian J0) ^ 2 = 1 := by
    have h0 : ((pfaffian J0) ^ 2 - 1) * ((pfaffian J0) ^ 2 + 1) = 0 := by linarith
    rcases mul_eq_zero.mp h0 with h | h
    · linarith
    · exfalso
      have hpos : (0 : ℚ) ≤ (pfaffian J0) ^ 2 := sq_nonneg _
      linarith
  have h0 : (pfaffian J0 - 1) * (pfaffian J0 + 1) = 0 := by linarith
  rcases mul_eq_zero.mp h0 with h | h
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

end PfaffianDet

end Pfaffian

section SignedTranslations

/-- The vector space `𝔽₂^s = (Fin s → ZMod 2)`. -/
abbrev 𝔽₂ (s : ℕ) := Fin s → ZMod 2

private lemma zmod2_add_self {s : ℕ} (x : 𝔽₂ s) : x + x = 0 := by
  ext i
  exact CharTwo.add_self_eq_zero (x i)

private lemma zmod2_eq_add_iff {s : ℕ} (x y v : 𝔽₂ s) : x = y + v ↔ y = x + v := by
  constructor <;> rintro rfl
  · rw [add_assoc, zmod2_add_self, add_zero]
  · rw [add_assoc, zmod2_add_self, add_zero]

private lemma neg_one_pow_zmod_add (u v : ZMod 2) :
    (-1 : ℚ) ^ (u + v).val = (-1 : ℚ) ^ u.val * (-1 : ℚ) ^ v.val := by
  have hz : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have h0 : (0 : ZMod 2).val = 0 := by decide
  have h1 : (1 : ZMod 2).val = 1 := by decide
  have h2 : (1 + 1 : ZMod 2).val = 0 := by decide
  rcases hz u with rfl | rfl <;> rcases hz v with rfl | rfl <;>
    simp only [add_zero, zero_add, h0, h1, h2] <;> norm_num

private lemma neg_one_pow_zmod_add_one (u : ZMod 2) :
    (-1 : ℚ) ^ (u + 1).val = -((-1 : ℚ) ^ u.val) := by
  have hz : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have h0 : (0 : ZMod 2).val = 0 := by decide
  have h1 : (1 : ZMod 2).val = 1 := by decide
  have h2 : (1 + 1 : ZMod 2).val = 0 := by decide
  rcases hz u with rfl | rfl <;>
    simp only [zero_add, h0, h1, h2] <;> norm_num

/-- Signed translation matrix `W(a, β)` on `𝔽₂ s` over `ℚ`:
`(W a β) x y = (-1)^(β x).val` if `y = x + a`, and `0` otherwise. -/
def W {s : ℕ} (a : 𝔽₂ s) (β : 𝔽₂ s →ₗ[ZMod 2] ZMod 2) :
    Matrix (𝔽₂ s) (𝔽₂ s) ℚ :=
  Matrix.of fun x y => if y = x + a then (-1 : ℚ) ^ (β x).val else 0

@[local simp] lemma W_apply {s : ℕ} (a : 𝔽₂ s)
    (β : 𝔽₂ s →ₗ[ZMod 2] ZMod 2) (x y : 𝔽₂ s) :
    W a β x y = if y = x + a then (-1 : ℚ) ^ (β x).val else 0 := rfl

lemma W_diag_zero {s : ℕ} {a : 𝔽₂ s} (ha : a ≠ 0)
    (β : 𝔽₂ s →ₗ[ZMod 2] ZMod 2) (x : 𝔽₂ s) :
    W a β x x = 0 := by
  have hne : x ≠ x + a :=
    fun h => ha (by simpa using (add_left_cancel (a := x) (by simpa using h)).symm)
  simp [W, hne]

lemma W_skew {s : ℕ} {a : 𝔽₂ s}
    {β : 𝔽₂ s →ₗ[ZMod 2] ZMod 2} (hβ : β a = 1) (x y : 𝔽₂ s) :
    W a β x y = -W a β y x := by
  by_cases h : y = x + a
  · have h' : x = y + a := (zmod2_eq_add_iff x y a).mpr h
    simp only [W, Matrix.of_apply]
    rw [if_pos h, if_pos h', h, map_add, hβ, neg_one_pow_zmod_add_one, neg_neg]
  · have h' : ¬(x = y + a) := fun hc => h ((zmod2_eq_add_iff x y a).mp hc)
    simp only [W, Matrix.of_apply]
    rw [if_neg h, if_neg h', neg_zero]

lemma W_mul {s : ℕ} (a c : 𝔽₂ s) (β γ : 𝔽₂ s →ₗ[ZMod 2] ZMod 2) :
    W a β * W c γ = ((-1 : ℚ) ^ (γ a).val) • W (a + c) (β + γ) := by
  ext x y
  simp only [Matrix.mul_apply, W_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (x + a)]
  · by_cases hy : y = x + a + c
    · have hy' : y = x + (a + c) := by simpa [add_assoc] using hy
      rw [if_pos rfl, if_pos hy, if_pos hy']
      simp only [LinearMap.add_apply, map_add, neg_one_pow_zmod_add]
      ring
    · have hy' : y ≠ x + (a + c) := fun h => hy (by simpa [add_assoc] using h)
      rw [if_pos rfl, if_neg hy, if_neg hy']
      simp
  · intro z _ hz
    simp [hz]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma W_zero_zero {s : ℕ} : W (0 : 𝔽₂ s) (0 : 𝔽₂ s →ₗ[ZMod 2] ZMod 2) = 1 := by
  ext x y
  by_cases h : y = x <;> simp [W, Matrix.one_apply, h, eq_comm]

lemma W_comm {s : ℕ} (a c : 𝔽₂ s) (β γ : 𝔽₂ s →ₗ[ZMod 2] ZMod 2) :
    W a β * W c γ = ((-1 : ℚ) ^ (β c + γ a).val) • (W c γ * W a β) := by
  rw [W_mul, W_mul, smul_smul, add_comm c a, add_comm γ β, neg_one_pow_zmod_add (β c) (γ a)]
  ext x y
  simp only [Matrix.smul_apply, smul_eq_mul]
  have hbc : (-1 : ℚ) ^ (β c).val * (-1 : ℚ) ^ (β c).val = 1 := by
    have hlt : (β c).val < 2 := ZMod.val_lt (β c)
    interval_cases (β c).val <;> norm_num
  calc (-1 : ℚ) ^ (γ a).val * W (a + c) (β + γ) x y
    _ = (-1 : ℚ) ^ (γ a).val * (((-1 : ℚ) ^ (β c).val * (-1 : ℚ) ^ (β c).val) *
        W (a + c) (β + γ) x y) := by rw [hbc, one_mul]
    _ = (-1 : ℚ) ^ (β c).val * (-1 : ℚ) ^ (γ a).val * (-1 : ℚ) ^ (β c).val *
        W (a + c) (β + γ) x y := by ring

lemma W_trace_zero_of_ne {s : ℕ} {a : 𝔽₂ s} {β : 𝔽₂ s →ₗ[ZMod 2] ZMod 2}
    (hne : a ≠ 0 ∨ β ≠ 0) : Matrix.trace (W a β) = 0 := by
  rcases hne with ha | hβ
  · simp only [Matrix.trace, Matrix.diag_apply]
    exact Finset.sum_eq_zero fun x _ => W_diag_zero ha β x
  · by_cases ha : a ≠ 0
    · simp only [Matrix.trace, Matrix.diag_apply]
      exact Finset.sum_eq_zero fun x _ => W_diag_zero ha β x
    · push Not at ha
      subst ha
      have hex : ∃ u : 𝔽₂ s, β u ≠ 0 := by
        by_contra h
        push Not at h
        exact hβ (LinearMap.ext fun u => h u)
      rcases hex with ⟨u, hu⟩
      have hu1 : β u = 1 := by
        have : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
        exact this _ hu
      have hsum : Matrix.trace (W (0 : 𝔽₂ s) β) = -Matrix.trace (W (0 : 𝔽₂ s) β) := by
        simp only [Matrix.trace, Matrix.diag_apply, W_apply, add_zero, ↓reduceIte]
        conv_lhs =>
          rw [← Equiv.sum_comp (Equiv.addRight u) (fun x => (-1 : ℚ) ^ (β x).val)]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [Equiv.coe_addRight, map_add, hu1, neg_one_pow_zmod_add_one]
      linarith

lemma J0_sq_eq_neg_one {s : ℕ} {e : 𝔽₂ s}
    {es : 𝔽₂ s →ₗ[ZMod 2] ZMod 2} (hes : es e = 1) :
    W e es * W e es = -1 := by
  have hes2 : es + es = 0 := LinearMap.ext fun x => CharTwo.add_self_eq_zero (es x)
  have h1 : (1 : ZMod 2).val = 1 := by decide
  rw [W_mul, zmod2_add_self, hes2, W_zero_zero, hes, h1]
  norm_num

end SignedTranslations

section Certificate

private lemma prod_add_t_coeff_univ {M : ℕ} {α : Type*} (S : Finset α) (hS : S.card = M)
    (c : α → ℚ) (a : α → Fin M → ℚ) :
    (∏ p ∈ S, (algebraMap ℚ (SquarefreePoly M) (c p) +
      ∑ i : Fin M, SquarefreePoly.t i * algebraMap ℚ (SquarefreePoly M) (a p i))).coeff
      Finset.univ =
    (∏ p ∈ S, ∑ i : Fin M,
      SquarefreePoly.t i * algebraMap ℚ (SquarefreePoly M) (a p i)).coeff Finset.univ := by
  classical
  let f : α → SquarefreePoly M := fun p => algebraMap ℚ (SquarefreePoly M) (c p)
  let g : α → SquarefreePoly M := fun p =>
    ∑ i : Fin M, SquarefreePoly.t i * algebraMap ℚ (SquarefreePoly M) (a p i)
  change (∏ p ∈ S, (f p + g p)).coeff Finset.univ = (∏ p ∈ S, g p).coeff Finset.univ
  rw [Finset.prod_add, SquarefreePoly.finset_sum_coeff]
  rw [Finset.sum_eq_single ∅]
  · simp
  · intro T hT hne
    have hTsub : T ⊆ S := Finset.mem_powerset.mp hT
    have hTne : T.Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
    have hSTsub : S \ T ⊂ S := Finset.sdiff_ssubset hTsub hTne
    have hSTlt : (S \ T).card < M := hS ▸ Finset.card_lt_card hSTsub
    have hcoeff : ∀ (k : ℕ) (U : Finset α), U.card < M → U.card = k →
        ∀ (h : α → SquarefreePoly M),
        (∀ p ∈ U, ∀ A : Finset (Fin M), (h p).coeff A ≠ 0 → A.card = 1) →
        ∀ A : Finset (Fin M), (∏ p ∈ U, h p).coeff A ≠ 0 → A.card ≤ U.card := by
      intro k
      induction k with
      | zero =>
        intro U _ hk _ _ A hA
        have hU : U = ∅ := Finset.card_eq_zero.mp hk
        subst hU
        simp only [Finset.prod_empty, SquarefreePoly.one_coeff] at hA
        split_ifs at hA with hA0
        · simp [hA0]
        · exact absurd rfl hA
      | succ k ih =>
        intro U hU hk h hh A hA
        have hUne : U.Nonempty := Finset.card_pos.mp (by omega)
        rcases hUne with ⟨p, hp⟩
        rw [← Finset.insert_erase hp, Finset.prod_insert (Finset.notMem_erase p U)] at hA
        rw [SquarefreePoly.mul_coeff] at hA
        obtain ⟨B, hB, hBne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hA
        have hpB : (h p).coeff B ≠ 0 := left_ne_zero_of_mul hBne
        have hrest : (∏ q ∈ U.erase p, h q).coeff (A \ B) ≠ 0 := right_ne_zero_of_mul hBne
        have hBcard : B.card = 1 := hh p hp B hpB
        have hUcard : (U.erase p).card = k := by
          rw [Finset.card_erase_of_mem hp, hk]; omega
        have hUlt : (U.erase p).card < M := by omega
        have hrest_le : (A \ B).card ≤ (U.erase p).card :=
          ih (U.erase p) hUlt hUcard h (fun q hq => hh q (Finset.mem_of_mem_erase hq)) (A \ B) hrest
        have hBA : B ⊆ A := Finset.mem_powerset.mp hB
        have hAcard : A.card = B.card + (A \ B).card := by
          rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_right,
            Finset.union_sdiff_of_subset hBA]
        rw [Finset.card_erase_of_mem hp] at hrest_le
        omega
    have hg_supp : ∀ p ∈ S \ T, ∀ A : Finset (Fin M), (g p).coeff A ≠ 0 → A.card = 1 := by
      intro p _ A hA
      simp only [g, SquarefreePoly.finset_sum_coeff] at hA
      obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hA
      rw [mul_comm, ← Algebra.smul_def, SquarefreePoly.smul_coeff,
        SquarefreePoly.t_coeff] at hi
      split_ifs at hi with hAi
      · simp [hAi]
      · simp at hi
    have hscalar : (∏ p ∈ T, f p) =
        algebraMap ℚ (SquarefreePoly M) (∏ p ∈ T, c p) := by
      simp [f, map_prod]
    rw [hscalar, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      SquarefreePoly.smul_coeff]
    by_cases h0 : (∏ p ∈ S \ T, g p).coeff Finset.univ = 0
    · simp [h0]
    · exfalso
      have hle := hcoeff (S \ T).card (S \ T) hSTlt rfl g hg_supp Finset.univ h0
      simp only [Finset.card_univ, Fintype.card_fin] at hle
      omega
  · intro h; exact absurd (Finset.mem_powerset.mpr (Finset.empty_subset S)) h

/-- The matrix `J0 + ∑ i, t_i • J(v_i, η_i)` over `SquarefreePoly M`. -/
noncomputable def certMatrix {s M : ℕ} (J0 : Matrix (𝔽₂ s) (𝔽₂ s) ℚ)
    (v : Fin M → 𝔽₂ s) (η : Fin M → (𝔽₂ s →ₗ[ZMod 2] ZMod 2)) :
    Matrix (𝔽₂ s) (𝔽₂ s) (SquarefreePoly M) :=
  J0.map (algebraMap ℚ (SquarefreePoly M)) +
    ∑ i : Fin M, SquarefreePoly.t i • (W (v i) (η i)).map (algebraMap ℚ (SquarefreePoly M))

/-- Normalized Pfaffian `F = Pf(J0) • Pf(J0 + ∑ t_i J_i)` in `SquarefreePoly M`. -/
noncomputable def certPoly {s M : ℕ} [LinearOrder (𝔽₂ s)]
    (J0 : Matrix (𝔽₂ s) (𝔽₂ s) ℚ) (v : Fin M → 𝔽₂ s)
    (η : Fin M → (𝔽₂ s →ₗ[ZMod 2] ZMod 2)) : SquarefreePoly M :=
  pfaffian J0 • pfaffian (certMatrix J0 v η)

/-- Lemma `lem:certificate` (part a): `F ∅ = 1`. -/
theorem certificate_empty {s M : ℕ} [LinearOrder (𝔽₂ s)]
    {J0 : Matrix (𝔽₂ s) (𝔽₂ s) ℚ} (hdiag : ∀ x, J0 x x = 0)
    (hskew : ∀ x y, J0 x y = -J0 y x) (hsq : J0 * J0 = -1)
    (heven : Even (Fintype.card (𝔽₂ s)))
    (v : Fin M → 𝔽₂ s) (η : Fin M → (𝔽₂ s →ₗ[ZMod 2] ZMod 2)) :
    (certPoly J0 v η).coeff ∅ = 1 := by
  have heval : SquarefreePoly.evalZero (certPoly J0 v η) =
      pfaffian J0 * pfaffian J0 := by
    have hmap : (certMatrix J0 v η).map SquarefreePoly.evalZero = J0 := by
      ext x y
      simp only [certMatrix, Matrix.map_apply, Matrix.add_apply, Matrix.sum_apply,
        Matrix.smul_apply, smul_eq_mul, map_add, map_sum, map_mul,
        SquarefreePoly.evalZero_t, zero_mul, Finset.sum_const_zero, add_zero]
      rfl
    have hev_alg : SquarefreePoly.evalZero (algebraMap ℚ (SquarefreePoly M) (pfaffian J0)) =
        pfaffian J0 := rfl
    rw [certPoly, Algebra.smul_def, map_mul,
      RingHom.map_pfaffian SquarefreePoly.evalZero (certMatrix J0 v η), hev_alg, hmap]
  rw [← SquarefreePoly.evalZero_apply, heval]
  have hpf : pfaffian J0 = 1 ∨ pfaffian J0 = -1 :=
    pfaffian_J0 hdiag hskew (by convert hsq) (by convert heven)
  rcases hpf with h | h <;> rw [h] <;> norm_num

/-- Lemma `lem:certificate` (part b1): if `F Finset.univ ≠ 0`, then
`[t₁⋯t_M] Pf(∑ t_i J_i) ≠ 0`. -/
theorem certificate_univ_ne_zero {s M : ℕ} [LinearOrder (𝔽₂ s)]
    (hcard : Fintype.card (𝔽₂ s) = 2 * M)
    (J0 : Matrix (𝔽₂ s) (𝔽₂ s) ℚ) (v : Fin M → 𝔽₂ s)
    (η : Fin M → (𝔽₂ s →ₗ[ZMod 2] ZMod 2))
    (hne : (certPoly J0 v η).coeff Finset.univ ≠ 0) :
    (pfaffian (∑ i : Fin M,
      SquarefreePoly.t i • (W (v i) (η i)).map (algebraMap ℚ (SquarefreePoly M)))).coeff
      Finset.univ ≠ 0 := by
  simp only [certPoly, SquarefreePoly.smul_coeff, ne_eq, mul_eq_zero, not_or] at hne
  have hpf_eq :
      (pfaffian (certMatrix J0 v η)).coeff Finset.univ =
      (pfaffian (∑ i : Fin M, SquarefreePoly.t i •
        (W (v i) (η i)).map (algebraMap ℚ (SquarefreePoly M)))).coeff Finset.univ := by
    simp only [pfaffian, SquarefreePoly.finset_sum_coeff, Units.smul_def,
      ← Int.cast_smul_eq_zsmul ℚ]
    refine Finset.sum_congr rfl fun μ _ => ?_
    simp only [SquarefreePoly.smul_coeff]
    congr 1
    have hμcard : μ.pairs.card = M := by
      have := μ.card_eq_two_mul_pairs
      omega
    have hprod := prod_add_t_coeff_univ μ.pairs hμcard
      (fun p => J0 p.1 p.2) (fun p i => W (v i) (η i) p.1 p.2)
    simpa only [certMatrix, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.map_apply, smul_eq_mul] using hprod
  rw [← hpf_eq]
  exact hne.2

/-- Lemma `lem:certificate` (part b2): if `[t₁⋯t_M] Pf(∑ t_i J_i) ≠ 0`, then
there exists a bijection `e : Fin M × Fin 2 ≃ 𝔽₂ s` realizing `v`, i.e.
`∀ i, e (i, 0) + e (i, 1) = v i`. -/
theorem realization_of_Z_ne_zero {s M : ℕ} [LinearOrder (𝔽₂ s)]
    (hcard : Fintype.card (𝔽₂ s) = 2 * M)
    (v : Fin M → 𝔽₂ s) (η : Fin M → (𝔽₂ s →ₗ[ZMod 2] ZMod 2))
    (hne : (pfaffian (∑ i : Fin M,
      SquarefreePoly.t i • (W (v i) (η i)).map (algebraMap ℚ (SquarefreePoly M)))).coeff
      Finset.univ ≠ 0) :
    ∃ e : Fin M × Fin 2 ≃ 𝔽₂ s, ∀ i, e (i, 0) + e (i, 1) = v i := by
  classical
  simp only [pfaffian, SquarefreePoly.finset_sum_coeff] at hne
  obtain ⟨μ, _, hμne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  simp only [Units.smul_def, ← Int.cast_smul_eq_zsmul ℚ, SquarefreePoly.smul_coeff] at hμne
  have hprod_ne : (∏ p ∈ μ.pairs, ∑ i : Fin M,
      (SquarefreePoly.t i * algebraMap ℚ (SquarefreePoly M) (W (v i) (η i) p.1 p.2))).coeff
      Finset.univ ≠ 0 := by
    simpa only [Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
      using right_ne_zero_of_mul hμne
  rw [Finset.prod_sum, SquarefreePoly.finset_sum_coeff] at hprod_ne
  obtain ⟨φ, _, hφne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hprod_ne
  let ψ : μ.pairs → Fin M := fun p => φ p.1 p.2
  have hφ_split : (∏ p ∈ μ.pairs.attach,
      SquarefreePoly.t (φ p.1 p.2) *
      algebraMap ℚ (SquarefreePoly M) (W (v (φ p.1 p.2)) (η (φ p.1 p.2)) p.1.1 p.1.2)) =
      (∏ p : μ.pairs, W (v (ψ p)) (η (ψ p)) p.1.1 p.1.2) •
      (∏ p : μ.pairs, SquarefreePoly.t (ψ p)) := by
    rw [Finset.prod_mul_distrib, mul_comm, Algebra.smul_def, map_prod]
    rfl
  rw [hφ_split, SquarefreePoly.smul_coeff, ne_eq, mul_eq_zero, not_or] at hφne
  have ht_ne : (∏ p : μ.pairs, SquarefreePoly.t (ψ p)).coeff Finset.univ ≠ 0 := hφne.2
  have hW_ne : ∀ p : μ.pairs, W (v (ψ p)) (η (ψ p)) p.1.1 p.1.2 ≠ 0 := by
    intro p hp
    apply hφne.1
    exact Finset.prod_eq_zero (Finset.mem_univ p) hp
  have himg_eq : Finset.univ.image ψ = Finset.univ := by
    by_contra hnot
    have hcoeff0 : ∀ (U : Finset μ.pairs) (χ : μ.pairs → Fin M),
        ∀ A : Finset (Fin M), (∏ p ∈ U, SquarefreePoly.t (χ p)).coeff A ≠ 0 →
        A ⊆ U.image χ := by
      intro U
      induction U using Finset.induction with
      | empty =>
        intro χ A hA
        simp only [Finset.prod_empty, SquarefreePoly.one_coeff] at hA
        split_ifs at hA with hA0
        · simp [hA0]
        · exact absurd rfl hA
      | @insert a U ha ih =>
        intro χ A hA
        rw [Finset.prod_insert ha, SquarefreePoly.mul_coeff] at hA
        obtain ⟨B, hB, hBne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hA
        have haB : (SquarefreePoly.t (χ a)).coeff B ≠ 0 := left_ne_zero_of_mul hBne
        have hrest : (∏ p ∈ U, SquarefreePoly.t (χ p)).coeff (A \ B) ≠ 0 :=
          right_ne_zero_of_mul hBne
        simp only [SquarefreePoly.t_coeff] at haB
        split_ifs at haB with hBa
        · subst hBa
          have hsub := ih χ (A \ {χ a}) hrest
          intro x hx
          by_cases hxa : x = χ a
          · rw [hxa, Finset.image_insert]; exact Finset.mem_insert_self _ _
          · rw [Finset.image_insert]
            exact Finset.mem_insert_of_mem
              (hsub (Finset.mem_sdiff.mpr ⟨hx, Finset.notMem_singleton.mpr hxa⟩))
        · exact absurd rfl haB
    have hsub := hcoeff0 Finset.univ ψ Finset.univ ht_ne
    exact hnot (Finset.eq_univ_iff_forall.mpr fun i => hsub (Finset.mem_univ i))
  have hμcard : Fintype.card μ.pairs = M := by
    have := μ.card_eq_two_mul_pairs
    simp only [Fintype.card_coe]
    omega
  have hψ_surj : Function.Surjective ψ := by
    intro i
    have hi : i ∈ Finset.univ.image ψ := himg_eq ▸ Finset.mem_univ i
    rcases Finset.mem_image.mp hi with ⟨p, _, hp⟩
    exact ⟨p, hp⟩
  have hψ_bij : Function.Bijective ψ :=
    (Fintype.bijective_iff_surjective_and_card ψ).mpr ⟨hψ_surj, by simp [hμcard]⟩
  let eψ := Equiv.ofBijective ψ hψ_bij
  refine ⟨(Equiv.prodCongr eψ.symm (Equiv.refl (Fin 2))).trans μ.pairEquiv, ?_⟩
  intro i
  simp only [Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply]
  let p := eψ.symm i
  have hpW := hW_ne p
  have hpi : ψ p = i := eψ.apply_symm_apply i
  change W (v (ψ p)) (η (ψ p)) p.1.1 p.1.2 ≠ 0 at hpW
  rw [hpi, W_apply] at hpW
  split_ifs at hpW with hpair
  · have hpair_eq : μ.pairEquiv (p, 0) = p.1.1 := rfl
    have hpair_eq1 : μ.pairEquiv (p, 1) = p.1.2 := rfl
    change μ.pairEquiv (p, 0) + μ.pairEquiv (p, 1) = v i
    rw [hpair_eq, hpair_eq1, hpair, ← add_assoc, zmod2_add_self, zero_add]
  · exact absurd rfl hpW

/-- Lemma `lem:certificate`: if `F Finset.univ ≠ 0`, then `v` has a realization. -/
theorem certificate_realization {s M : ℕ} [LinearOrder (𝔽₂ s)]
    (hcard : Fintype.card (𝔽₂ s) = 2 * M)
    (J0 : Matrix (𝔽₂ s) (𝔽₂ s) ℚ) (v : Fin M → 𝔽₂ s)
    (η : Fin M → (𝔽₂ s →ₗ[ZMod 2] ZMod 2))
    (hne : (certPoly J0 v η).coeff Finset.univ ≠ 0) :
    ∃ e : Fin M × Fin 2 ≃ 𝔽₂ s, ∀ i, e (i, 0) + e (i, 1) = v i :=
  realization_of_Z_ne_zero hcard v η (certificate_univ_ne_zero hcard J0 v η hne)

end Certificate

section TraceFormula

open Polynomial

/-- The matrix `B_i = - J0 * J_i` in `lem:trace`. -/
def B_mat {s M : ℕ} (J0 : Matrix (𝔽₂ s) (𝔽₂ s) ℚ)
    (v : Fin M → 𝔽₂ s) (η : Fin M → (𝔽₂ s →ₗ[ZMod 2] ZMod 2)) (i : Fin M) :
    Matrix (𝔽₂ s) (𝔽₂ s) ℚ :=
  -J0 * W (v i) (η i)

/-- The nilpotent matrix `X = ∑ i, t_i • B_i` over `SquarefreePoly M`. -/
noncomputable def X_mat {s M : ℕ} (J0 : Matrix (𝔽₂ s) (𝔽₂ s) ℚ)
    (v : Fin M → 𝔽₂ s) (η : Fin M → (𝔽₂ s →ₗ[ZMod 2] ZMod 2)) :
    Matrix (𝔽₂ s) (𝔽₂ s) (SquarefreePoly M) :=
  ∑ i : Fin M, SquarefreePoly.t i • (B_mat J0 v η i).map (algebraMap ℚ (SquarefreePoly M))

lemma certMatrix_eq_J0_mul_one_add {s M : ℕ} {J0 : Matrix (𝔽₂ s) (𝔽₂ s) ℚ}
    (hsq : J0 * J0 = -1) (v : Fin M → 𝔽₂ s)
    (η : Fin M → (𝔽₂ s →ₗ[ZMod 2] ZMod 2)) :
    certMatrix J0 v η =
      J0.map (algebraMap ℚ (SquarefreePoly M)) * (1 + X_mat J0 v η) := by
  rw [mul_add, mul_one, certMatrix]
  congr 1
  simp only [X_mat, Matrix.mul_sum, Matrix.mul_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  rw [← Matrix.map_mul]
  congr 1
  symm
  calc J0 * B_mat J0 v η i
    _ = J0 * (-J0 * W (v i) (η i)) := rfl
    _ = -(J0 * J0) * W (v i) (η i) := by simp [Matrix.mul_assoc]
    _ = W (v i) (η i) := by rw [hsq, neg_neg, one_mul]

/-- Identity `F^2 = det(I + X)` in `SquarefreePoly M`. -/
theorem F_sq_eq_det_one_add {s M : ℕ} [LinearOrder (𝔽₂ s)]
    {J0 : Matrix (𝔽₂ s) (𝔽₂ s) ℚ} (hdiag : ∀ x, J0 x x = 0)
    (hskew : ∀ x y, J0 x y = -J0 y x) (hsq : J0 * J0 = -1)
    (heven : Even (Fintype.card (𝔽₂ s)))
    {v : Fin M → 𝔽₂ s} (hv : ∀ i, v i ≠ 0)
    {η : Fin M → (𝔽₂ s →ₗ[ZMod 2] ZMod 2)} (hη : ∀ i, η i (v i) = 1) :
    (certPoly J0 v η) ^ 2 = (1 + X_mat J0 v η).det := by
  have hpf2 : (pfaffian J0) ^ 2 = 1 := by
    have hpf : pfaffian J0 = 1 ∨ pfaffian J0 = -1 :=
      pfaffian_J0 hdiag hskew (by convert hsq) (by convert heven)
    rcases hpf with h | h <;> rw [h] <;> norm_num
  have hdetJ0 : J0.det = 1 := by
    convert (pfaffian_sq_eq_det hdiag hskew).symm.trans hpf2
  have hdiag_c : ∀ x, certMatrix J0 v η x x = 0 := by
    intro x
    simp only [certMatrix, Matrix.add_apply, Matrix.map_apply, Matrix.sum_apply,
      Matrix.smul_apply, hdiag, map_zero, zero_add]
    exact Finset.sum_eq_zero fun i _ => by
      rw [W_diag_zero (hv i) (η i) x, map_zero, smul_zero]
  have hskew_c : ∀ x y, certMatrix J0 v η x y = -certMatrix J0 v η y x := by
    intro x y
    simp only [certMatrix, Matrix.add_apply, Matrix.map_apply, Matrix.sum_apply,
      Matrix.smul_apply, hskew x y, map_neg, neg_add, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [W_skew (hη i) x y, map_neg, smul_neg]
  have hdet_map : (J0.map (algebraMap ℚ (SquarefreePoly M))).det = 1 := by
    have h := (RingHom.map_det (algebraMap ℚ (SquarefreePoly M)) J0).symm
    rw [hdetJ0, map_one] at h
    exact h
  calc (certPoly J0 v η) ^ 2
    _ = (pfaffian J0 ^ 2) • (pfaffian (certMatrix J0 v η)) ^ 2 := by
      simp only [certPoly, Algebra.smul_def, mul_pow, map_pow]
    _ = (certMatrix J0 v η).det := by
      rw [hpf2, one_smul]
      convert pfaffian_sq_eq_det hdiag_c hskew_c
    _ = (J0.map (algebraMap ℚ (SquarefreePoly M)) * (1 + X_mat J0 v η)).det := by
      rw [certMatrix_eq_J0_mul_one_add hsq]
    _ = (J0.map (algebraMap ℚ (SquarefreePoly M))).det * (1 + X_mat J0 v η).det :=
      Matrix.det_mul _ _
    _ = (1 + X_mat J0 v η).det := by rw [hdet_map, one_mul]

private lemma derivative_finset_prod {ι R : Type*} [DecidableEq ι] [CommRing R]
    (s : Finset ι) (f : ι → R[X]) :
    derivative (∏ i ∈ s, f i) =
      ∑ i ∈ s, derivative (f i) * ∏ j ∈ s.erase i, f j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, derivative_mul, ih, Finset.sum_insert ha,
      Finset.erase_insert ha, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hia : i ≠ a := fun h => ha (h ▸ hi)
    have hna : a ∉ s.erase i := fun h => ha (Finset.mem_of_mem_erase h)
    rw [Finset.erase_insert_of_ne hia.symm, Finset.prod_insert hna]
    ring

/-- Jacobi's formula for the derivative of a polynomial matrix determinant. -/
theorem poly_derivative_det {α R : Type*} [Fintype α] [DecidableEq α] [CommRing R]
    (B : Matrix α α R[X]) :
    derivative B.det = Matrix.trace (Matrix.adjugate B * B.map derivative) := by
  classical
  rw [← Matrix.det_transpose B, Matrix.det_apply, map_sum]
  simp only [Units.smul_def, zsmul_eq_mul, Matrix.transpose_apply]
  have hterm : ∀ σ : Equiv.Perm α,
      derivative (((Equiv.Perm.sign σ : ℤ) : R[X]) * ∏ i : α, B i (σ i)) =
        ∑ i : α, ((Equiv.Perm.sign σ : ℤ) : R[X]) *
          (derivative (B i (σ i)) * ∏ j ∈ Finset.univ.erase i, B j (σ j)) := by
    intro σ
    rw [derivative_mul, derivative_intCast, zero_mul, zero_add, derivative_finset_prod,
      Finset.mul_sum]
  rw [Finset.sum_congr rfl fun σ _ => hterm σ]
  rw [Finset.sum_comm]
  have hrow : ∀ i : α, (∑ σ : Equiv.Perm α, ((Equiv.Perm.sign σ : ℤ) : R[X]) *
      (derivative (B i (σ i)) * ∏ j ∈ Finset.univ.erase i, B j (σ j))) =
      ∑ k : α, Matrix.adjugate B k i * derivative (B i k) := by
    intro i
    let v : α → R[X] := fun k => derivative (B i k)
    have h1 : (∑ σ : Equiv.Perm α, ((Equiv.Perm.sign σ : ℤ) : R[X]) *
        (v (σ i) * ∏ j ∈ Finset.univ.erase i, B j (σ j))) = (B.updateRow i v).det := by
      rw [← Matrix.det_transpose (B.updateRow i v), Matrix.det_apply]
      simp only [Units.smul_def, zsmul_eq_mul, Matrix.transpose_apply]
      refine Finset.sum_congr rfl fun σ _ => ?_
      congr 1
      rw [← Finset.mul_prod_erase Finset.univ (fun j => B.updateRow i v j (σ j))
        (Finset.mem_univ i)]
      simp only [Matrix.updateRow_self]
      congr 1
      refine Finset.prod_congr rfl fun j hj => ?_
      rw [Matrix.updateRow_ne (Finset.mem_erase.mp hj).1]
    have h2 : (B.updateRow i v).det = (B.transpose.updateCol i v).det := by
      rw [← Matrix.det_transpose (B.updateRow i v)]
      congr 1
      ext a b
      by_cases hb : b = i
      · subst hb; simp [Matrix.updateRow_self, Matrix.updateCol_self]
      · simp [Matrix.updateRow_ne hb, Matrix.updateCol_ne hb]
    have h3 : (B.transpose.updateCol i v).det = ∑ k : α, Matrix.adjugate B k i * v k := by
      change (B.transpose.cramer v) i = _
      rw [Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec,
        dotProduct, ← Matrix.adjugate_transpose]
      simp [Matrix.transpose_apply]
    rw [h1, h2, h3]
  simp_rw [hrow]
  rw [Finset.sum_comm]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.map_apply]

private lemma mat_pow_coeff_eq_zero_of_card_lt {α : Type*} [Fintype α] [DecidableEq α]
    {M : ℕ} {A : Matrix α α (SquarefreePoly M)} (hA : ∀ x y, (A x y).coeff ∅ = 0) :
    ∀ (k : ℕ) (S : Finset (Fin M)), S.card < k → ∀ x y, ((A ^ k) x y).coeff S = 0 := by
  intro k
  induction k with
  | zero => intro S hS; omega
  | succ k ih =>
    intro S hS x y
    rw [pow_succ, Matrix.mul_apply, SquarefreePoly.finset_sum_coeff]
    refine Finset.sum_eq_zero fun z _ => ?_
    rw [SquarefreePoly.mul_coeff]
    refine Finset.sum_eq_zero fun T hT => ?_
    by_cases hs0 : S \ T = ∅
    · simp [hs0, hA z y]
    · have hspos : 0 < (S \ T).card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hs0)
      have hTS : T ⊆ S := Finset.mem_powerset.mp hT
      have hTlt : T.card < k := by
        have := Finset.card_sdiff_add_card_eq_card hTS
        omega
      simp [ih T hTlt x z]

private lemma mat_pow_succ_eq_zero {α : Type*} [Fintype α] [DecidableEq α]
    {M : ℕ} {A : Matrix α α (SquarefreePoly M)} (hA : ∀ x y, (A x y).coeff ∅ = 0) :
    A ^ (M + 1) = 0 := by
  ext x y S
  exact mat_pow_coeff_eq_zero_of_card_lt hA (M + 1) S
    (Nat.lt_succ_of_le (by simpa using Finset.card_le_univ S)) x y

private lemma mat_nilp_pow_succ_eq_zero {α : Type*} [Fintype α] [DecidableEq α]
    {M : ℕ} {A : Matrix α α (SquarefreePoly M)} (hA : ∀ x y, (A x y).coeff ∅ = 0) :
    ((X : (SquarefreePoly M)[X]) • A.map (C : SquarefreePoly M →+* (SquarefreePoly M)[X])) ^
      (M + 1) = 0 := by
  have hpow : ∀ k : ℕ,
      ((X : (SquarefreePoly M)[X]) •
          A.map (C : SquarefreePoly M →+* (SquarefreePoly M)[X])) ^ k =
      (X : (SquarefreePoly M)[X]) ^ k •
        (A ^ k).map (C : SquarefreePoly M →+* (SquarefreePoly M)[X]) := by
    intro k
    induction k with
    | zero =>
      rw [pow_zero, pow_zero, one_smul, pow_zero, Matrix.map_one] <;> simp
    | succ k ih =>
      rw [pow_succ, ih, pow_succ, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        ← Matrix.map_mul, pow_succ]
  rw [hpow, mat_pow_succ_eq_zero hA]
  simp

/-- For any matrix `A` over `SquarefreePoly M` with entries in the maximal ideal `m`,
`log1p (det (1 + A) - 1) = ∑ m ∈ Icc 1 M, ((-1)^(m-1) / m) • trace (A^m)`. -/
theorem log1p_det_one_add_eq_trace_log {α : Type*} [Fintype α] [DecidableEq α]
    {M : ℕ} {A : Matrix α α (SquarefreePoly M)} (hA : ∀ x y, (A x y).coeff ∅ = 0) :
    SquarefreePoly.log1p ((1 + A).det - 1) =
      ∑ m ∈ Finset.Icc 1 M, (((-1 : ℚ) ^ (m - 1) / m) • Matrix.trace (A ^ m)) := by
  let Y : Matrix α α (SquarefreePoly M)[X] :=
    (X : (SquarefreePoly M)[X]) • A.map (C : SquarefreePoly M →+* (SquarefreePoly M)[X])
  let Bmat : Matrix α α (SquarefreePoly M)[X] := 1 + Y
  let Binv : Matrix α α (SquarefreePoly M)[X] := ∑ k ∈ Finset.range (M + 1), (-Y) ^ k
  have hYpow : (-Y) ^ (M + 1) = 0 := by
    rw [neg_pow, mat_nilp_pow_succ_eq_zero hA]
    simp
  have hBinv_mul : Binv * Bmat = 1 := by
    have h1 : Bmat = -(-Y - 1) := by simp [Bmat, sub_eq_add_neg]
    calc Binv * Bmat
      _ = -(Binv * (-Y - 1)) := by rw [h1, mul_neg]
      _ = -((-Y) ^ (M + 1) - 1) := by rw [geom_sum_mul (-Y) (M + 1)]
      _ = 1 := by rw [hYpow, zero_sub, neg_neg]
  let p : (SquarefreePoly M)[X] := Bmat.det - 1
  have hp_eval0 : p.eval 0 = 0 := by
    have hmap : Bmat.map (evalRingHom 0) = 1 := by
      ext x y
      by_cases hxy : x = y <;> simp [hxy, Bmat, Y, Matrix.one_apply]
    have hdet : Bmat.det.eval 0 = 1 := by
      change (evalRingHom 0) Bmat.det = 1
      rw [RingHom.map_det, show (evalRingHom 0).mapMatrix Bmat = Bmat.map (evalRingHom 0) from rfl,
        hmap, Matrix.det_one]
    simp [p, hdet]
  have hp_nilp : ∀ n, (p.coeff n).coeff ∅ = 0 := by
    intro n
    let ev : (SquarefreePoly M)[X] →+* ℚ[X] := mapRingHom SquarefreePoly.evalZero
    have hmap : Bmat.map ev = 1 := by
      ext x y
      by_cases hxy : x = y <;>
        simp [ev, Bmat, Y, hxy, Matrix.one_apply, coe_mapRingHom,
          SquarefreePoly.evalZero_apply, hA]
    have hdet : ev p = 0 := by
      simp only [p, map_sub, map_one]
      rw [RingHom.map_det, show ev.mapMatrix Bmat = Bmat.map ev from rfl,
        hmap, Matrix.det_one, sub_self]
    have hc := congrArg (fun q : ℚ[X] => q.coeff n) hdet
    simpa [ev, coeff_map, SquarefreePoly.evalZero_apply] using hc
  have hadj : Matrix.adjugate Bmat = Bmat.det • Binv := by
    calc Matrix.adjugate Bmat
      _ = (Binv * Bmat) * Matrix.adjugate Bmat := by rw [hBinv_mul, one_mul]
      _ = Binv * (Bmat * Matrix.adjugate Bmat) := Matrix.mul_assoc _ _ _
      _ = Binv * (Bmat.det • (1 : Matrix α α (SquarefreePoly M)[X])) := by
        rw [Matrix.mul_adjugate]
      _ = Bmat.det • Binv := by rw [Matrix.mul_smul, Matrix.mul_one]
  have hBmat_deriv : Bmat.map derivative = A.map C := by
    ext x y
    by_cases hxy : x = y <;>
      simp [Bmat, Y, hxy, derivative_C, derivative_X]
  let trLog : (SquarefreePoly M)[X] :=
    ∑ m ∈ Finset.Icc 1 M, (((-1 : ℚ) ^ (m - 1) / m) • (C (Matrix.trace (A ^ m)) * X ^ m))
  have htrLog_deriv : derivative trLog = Matrix.trace (Binv * A.map C) := by
    dsimp only [trLog]
    rw [map_sum]
    have hterm : ∀ m ∈ Finset.Icc 1 M,
        derivative ((((-1 : ℚ) ^ (m - 1) / m) • (C (Matrix.trace (A ^ m)) * X ^ m))) =
          (-1 : ℚ) ^ (m - 1) • (C (Matrix.trace (A ^ m)) * X ^ (m - 1)) := by
      intro m hm
      have hm0 : (m : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hm).1; omega)
      rw [derivative_smul, derivative_mul, derivative_C, zero_mul, zero_add, derivative_X_pow,
        Algebra.smul_def]
      have hm_eq : C (m : SquarefreePoly M) =
          algebraMap ℚ (SquarefreePoly M)[X] (m : ℚ) := by
        simp only [map_natCast]
      calc (algebraMap ℚ (SquarefreePoly M)[X]) ((-1 : ℚ) ^ (m - 1) / m) *
            (C (Matrix.trace (A ^ m)) * (C (m : SquarefreePoly M) * X ^ (m - 1)))
        _ = ((algebraMap ℚ (SquarefreePoly M)[X]) ((-1 : ℚ) ^ (m - 1) / m) *
              (algebraMap ℚ (SquarefreePoly M)[X]) (m : ℚ)) *
              (C (Matrix.trace (A ^ m)) * X ^ (m - 1)) := by
          rw [hm_eq]; ring
        _ = (algebraMap ℚ (SquarefreePoly M)[X]) (((-1 : ℚ) ^ (m - 1) / m) * m) *
              (C (Matrix.trace (A ^ m)) * X ^ (m - 1)) := by rw [← map_mul]
        _ = (-1 : ℚ) ^ (m - 1) • (C (Matrix.trace (A ^ m)) * X ^ (m - 1)) := by
          rw [div_mul_cancel₀ _ hm0, ← Algebra.smul_def]
    rw [Finset.sum_congr rfl hterm]
    have hbij : (∑ m ∈ Finset.Icc 1 M,
        (-1 : ℚ) ^ (m - 1) • (C (Matrix.trace (A ^ m)) * X ^ (m - 1))) =
        ∑ k ∈ Finset.range M, (-1 : ℚ) ^ k • (C (Matrix.trace (A ^ (k + 1))) * X ^ k) := by
      refine Finset.sum_bij (fun m _ => m - 1) ?_ ?_ ?_ ?_
      · intro m hm; rw [Finset.mem_range]; have := Finset.mem_Icc.mp hm; omega
      · intro m₁ hm₁ m₂ hm₂ h
        have := (Finset.mem_Icc.mp hm₁).1
        have := (Finset.mem_Icc.mp hm₂).1
        omega
      · intro k hk
        refine ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega,
          by have := Finset.mem_range.mp hk; omega⟩, rfl⟩
      · intro m hm
        have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
        rw [Nat.sub_add_cancel hm1]
    rw [hbij]
    dsimp only [Binv]
    rw [Matrix.sum_mul, Matrix.trace_sum, Finset.sum_range_succ]
    have hpow_negY : ∀ k : ℕ,
        (-Y) ^ k = (-(X : (SquarefreePoly M)[X])) ^ k • (A ^ k).map C := by
      intro k
      induction k with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, ih, pow_succ, Matrix.smul_mul]
        dsimp only [Y]
        rw [← neg_smul, Matrix.mul_smul, smul_smul, ← Matrix.map_mul,
          ← pow_succ (-(X : (SquarefreePoly M)[X])) n, ← pow_succ A n]
    have hMzero : Matrix.trace ((-Y) ^ M * A.map C) = 0 := by
      rw [hpow_negY M, Matrix.smul_mul, ← Matrix.map_mul, ← pow_succ,
        mat_pow_succ_eq_zero hA]
      simp
    rw [hMzero, add_zero]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hpow_negY k, Matrix.smul_mul, ← Matrix.map_mul, ← pow_succ, Matrix.trace_smul]
    have htr : Matrix.trace ((A ^ (k + 1)).map C) = C (Matrix.trace (A ^ (k + 1))) := by
      simp [Matrix.trace, Matrix.diag]
    rw [htr, smul_eq_mul, Algebra.smul_def, map_pow, map_neg, map_one]
    ring
  have hp_deriv : derivative p = (1 + p) * derivative trLog := by
    calc derivative p
      _ = derivative Bmat.det := by simp [p]
      _ = Matrix.trace (Matrix.adjugate Bmat * Bmat.map derivative) := poly_derivative_det Bmat
      _ = Matrix.trace ((Bmat.det • Binv) * A.map C) := by rw [hadj, hBmat_deriv]
      _ = Bmat.det * Matrix.trace (Binv * A.map C) := by
        rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
      _ = (1 + p) * derivative trLog := by simp [p, htrLog_deriv]
  have hderiv_eq : derivative (SquarefreePoly.log1pPoly p) = derivative trLog := by
    rw [SquarefreePoly.derivative_log1pPoly hp_nilp, hp_deriv, ← mul_assoc,
      mul_comm (SquarefreePoly.inv1pPoly p) (1 + p),
      SquarefreePoly.one_add_mul_inv1pPoly hp_nilp, one_mul]
  have hdiff_deriv : derivative (SquarefreePoly.log1pPoly p - trLog) = 0 := by
    rw [derivative_sub, hderiv_eq, sub_self]
  have hconst := SquarefreePoly.eq_C_of_derivative_eq_zero_rat hdiff_deriv
  have htrLog_eval0 : trLog.eval 0 = 0 := by
    dsimp only [trLog]
    rw [eval_finsetSum]
    refine Finset.sum_eq_zero fun m hm => ?_
    have hm0 : m ≠ 0 := by have := (Finset.mem_Icc.mp hm).1; omega
    simp [eval_smul, eval_mul, eval_pow, zero_pow hm0]
  have heval0 : (SquarefreePoly.log1pPoly p - trLog).eval 0 = 0 := by
    rw [eval_sub, SquarefreePoly.eval_zero_log1pPoly hp_eval0, htrLog_eval0, sub_zero]
  have hpoly_eq : SquarefreePoly.log1pPoly p = trLog := by
    have hcoeff0 : (SquarefreePoly.log1pPoly p - trLog).coeff 0 = 0 := by
      rw [Polynomial.coeff_zero_eq_eval_zero, heval0]
    rw [hcoeff0, map_zero] at hconst
    exact sub_eq_zero.mp hconst
  have heval1 := congrArg (Polynomial.eval 1) hpoly_eq
  have hLHS : (SquarefreePoly.log1pPoly p).eval 1 = SquarefreePoly.log1p ((1 + A).det - 1) := by
    have hp1 : p.eval 1 = (1 + A).det - 1 := by
      have hmap1 : Bmat.map (evalRingHom 1) = 1 + A := by
        ext x y
        by_cases hxy : x = y <;> simp [hxy, Bmat, Y]
      simp only [p, eval_sub, eval_one]
      change (evalRingHom 1) Bmat.det - 1 = (1 + A).det - 1
      rw [RingHom.map_det, show (evalRingHom 1).mapMatrix Bmat = Bmat.map (evalRingHom 1) from rfl,
        hmap1]
    simp [SquarefreePoly.log1pPoly, SquarefreePoly.log1p, eval_finsetSum, eval_smul, eval_pow, hp1]
  have hRHS : trLog.eval 1 =
      ∑ m ∈ Finset.Icc 1 M, (((-1 : ℚ) ^ (m - 1) / m) • Matrix.trace (A ^ m)) := by
    simp [trLog, eval_finsetSum, eval_smul, eval_mul, eval_pow]
  rw [hLHS, hRHS] at heval1
  exact heval1

/-- `2 • log F = trace (log (1 + X))` in `SquarefreePoly M`. -/
theorem two_smul_log1p_F_eq_trace_log {s M : ℕ} [LinearOrder (𝔽₂ s)]
    {J0 : Matrix (𝔽₂ s) (𝔽₂ s) ℚ} (hdiag : ∀ x, J0 x x = 0)
    (hskew : ∀ x y, J0 x y = -J0 y x) (hsq : J0 * J0 = -1)
    (heven : Even (Fintype.card (𝔽₂ s)))
    {v : Fin M → 𝔽₂ s} (hv : ∀ i, v i ≠ 0)
    {η : Fin M → (𝔽₂ s →ₗ[ZMod 2] ZMod 2)} (hη : ∀ i, η i (v i) = 1) :
    (2 : ℚ) • SquarefreePoly.log1p (certPoly J0 v η - 1) =
      ∑ m ∈ Finset.Icc 1 M,
        (((-1 : ℚ) ^ (m - 1) / m) • Matrix.trace ((X_mat J0 v η) ^ m)) := by
  have hF0 : (certPoly J0 v η).coeff ∅ = 1 :=
    certificate_empty hdiag hskew hsq heven v η
  have hg : (certPoly J0 v η - 1).coeff ∅ = 0 := by
    simp [SquarefreePoly.sub_coeff, SquarefreePoly.one_coeff, hF0]
  have hmul : (certPoly J0 v η - 1) + (certPoly J0 v η - 1) +
      (certPoly J0 v η - 1) * (certPoly J0 v η - 1) = (certPoly J0 v η) ^ 2 - 1 := by ring
  have h2 : (2 : ℚ) • SquarefreePoly.log1p (certPoly J0 v η - 1) =
      SquarefreePoly.log1p ((certPoly J0 v η) ^ 2 - 1) := by
    calc (2 : ℚ) • SquarefreePoly.log1p (certPoly J0 v η - 1)
      _ = SquarefreePoly.log1p (certPoly J0 v η - 1) +
          SquarefreePoly.log1p (certPoly J0 v η - 1) := by
        rw [← one_add_one_eq_two, add_smul, one_smul]
      _ = SquarefreePoly.log1p ((certPoly J0 v η - 1) + (certPoly J0 v η - 1) +
          (certPoly J0 v η - 1) * (certPoly J0 v η - 1)) :=
        (SquarefreePoly.log1p_mul hg hg).symm
      _ = SquarefreePoly.log1p ((certPoly J0 v η) ^ 2 - 1) := by rw [hmul]
  have hX0 : ∀ x y, (X_mat J0 v η x y).coeff ∅ = 0 := by
    intro x y
    simp only [X_mat, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply,
      SquarefreePoly.finset_sum_coeff, smul_eq_mul]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [mul_comm, ← Algebra.smul_def, SquarefreePoly.smul_coeff, SquarefreePoly.t_coeff]
    simp
  rw [h2, F_sq_eq_det_one_add hdiag hskew hsq heven hv hη]
  exact log1p_det_one_add_eq_trace_log hX0

private lemma t_mul_self_eq_zero {M : ℕ} (i : Fin M) :
    (SquarefreePoly.t i : SquarefreePoly M) * SquarefreePoly.t i = 0 := by
  ext S
  rw [SquarefreePoly.mul_coeff, SquarefreePoly.zero_coeff]
  refine Finset.sum_eq_zero fun A hA => ?_
  simp only [SquarefreePoly.t_coeff]
  split_ifs with h1 h2
  · exfalso
    have hi : i ∈ S \ A := by rw [h2]; exact Finset.mem_singleton_self i
    rw [h1] at hi
    exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_singleton_self i)
  · ring
  · ring
  · ring

private lemma prod_t_coeff_eq {M : ℕ} {m : ℕ} (f : Fin m → Fin M) (S : Finset (Fin M)) :
    (∏ j : Fin m, (SquarefreePoly.t (f j) : SquarefreePoly M)).coeff S =
      if Function.Injective f ∧ Finset.univ.image f = S then 1 else 0 := by
  by_cases hinj : Function.Injective f
  · have hprod : ∀ (U : Finset (Fin m)) (A : Finset (Fin M)),
        (∏ j ∈ U, (SquarefreePoly.t (f j) : SquarefreePoly M)).coeff A =
          if A = U.image f then 1 else 0 := by
      intro U
      induction U using Finset.induction with
      | empty =>
        intro A
        simp only [Finset.prod_empty, SquarefreePoly.one_coeff, Finset.image_empty]
        by_cases hA : A = ∅ <;> simp [hA]
      | @insert a U ha ih =>
        intro A
        rw [Finset.prod_insert ha, SquarefreePoly.mul_coeff]
        by_cases hfa : f a ∈ A
        · rw [Finset.sum_eq_single {f a}]
          · simp only [SquarefreePoly.t_coeff, ↓reduceIte, one_mul, ih (A \ {f a})]
            by_cases hA : A = (insert a U).image f
            · have hsub : A \ {f a} = U.image f := by
                rw [hA, Finset.image_insert]
                ext x
                simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton,
                  Finset.mem_image]
                constructor
                · rintro ⟨rfl | ⟨j, hj, rfl⟩, hx⟩
                  · exact absurd rfl hx
                  · exact ⟨j, hj, rfl⟩
                · rintro ⟨j, hj, rfl⟩
                  exact ⟨Or.inr ⟨j, hj, rfl⟩, fun h => ha (hinj h ▸ hj)⟩
              rw [if_pos hsub, if_pos hA]
            · have hsub : A \ {f a} ≠ U.image f := by
                intro heq
                apply hA
                have hAeq : insert (f a) (A \ {f a}) = A := by
                  ext x
                  by_cases hx : x = f a <;> simp [hx, hfa]
                rw [Finset.image_insert, ← heq, hAeq]
              rw [if_neg hsub, if_neg hA]
          · intro B _ hB
            simp only [SquarefreePoly.t_coeff]
            split_ifs with hBa
            · exact absurd hBa hB
            · ring
          · intro h
            exact absurd (Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hfa)) h
        · have hne : A ≠ (insert a U).image f := by
            intro heq
            apply hfa
            rw [heq, Finset.image_insert]
            exact Finset.mem_insert_self _ _
          simp only [hne, ↓reduceIte]
          refine Finset.sum_eq_zero fun B hB => ?_
          simp only [SquarefreePoly.t_coeff]
          split_ifs with hBa
          · exfalso; apply hfa
            exact (Finset.mem_powerset.mp hB) (hBa ▸ Finset.mem_singleton_self _)
          · ring
    rw [hprod Finset.univ S]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd ⟨hinj, h1.symm⟩ h2
    · exact absurd h2.2.symm h1
    · rfl
  · simp only [hinj, false_and, ↓reduceIte]
    have hnot := hinj
    rw [Function.Injective] at hnot
    push Not at hnot
    rcases hnot with ⟨j₁, j₂, hfeq, hne⟩
    have h0 : (∏ j : Fin m, (SquarefreePoly.t (f j) : SquarefreePoly M)) = 0 := by
      have hj1 : j₁ ∈ Finset.univ := Finset.mem_univ j₁
      have hj2 : j₂ ∈ Finset.univ.erase j₁ :=
        Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j₂⟩
      rw [← Finset.mul_prod_erase Finset.univ _ hj1,
        ← Finset.mul_prod_erase (Finset.univ.erase j₁) _ hj2,
        ← mul_assoc, hfeq, t_mul_self_eq_zero, zero_mul]
    simp [h0, SquarefreePoly.zero_coeff]

private lemma X_mat_pow_eq {s M : ℕ} (J0 : Matrix (𝔽₂ s) (𝔽₂ s) ℚ)
    (v : Fin M → 𝔽₂ s) (η : Fin M → (𝔽₂ s →ₗ[ZMod 2] ZMod 2))
    (m : ℕ) (x y : 𝔽₂ s) :
    ((X_mat J0 v η ^ m) x y) =
      ∑ f : Fin m → Fin M,
        (∏ j : Fin m, SquarefreePoly.t (f j)) *
          algebraMap ℚ (SquarefreePoly M)
            ((List.ofFn fun j : Fin m => B_mat J0 v η (f j)).prod x y) := by
  induction m generalizing x y with
  | zero =>
    simp only [pow_zero, Matrix.one_apply]
    rw [Fintype.sum_unique]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul, List.ofFn_zero, List.prod_nil,
      Matrix.one_apply]
    split_ifs <;> simp
  | succ m ih =>
    let snocFn : (Fin m → Fin M) → Fin M → (Fin (m + 1) → Fin M) :=
      fun g i => @Fin.snoc m (fun _ => Fin M) g i
    let e : (Fin (m + 1) → Fin M) ≃ (Fin m → Fin M) × Fin M :=
      { toFun := fun f => (fun j => f j.castSucc, f (Fin.last m))
        invFun := fun p => snocFn p.1 p.2
        left_inv := fun f => by
          ext j
          refine Fin.lastCases ?_ ?_ j <;> simp [snocFn]
        right_inv := fun ⟨g, i⟩ => by
          ext <;> simp [snocFn] }
    have hsum :
        (∑ f : Fin (m + 1) → Fin M,
          (∏ j : Fin (m + 1), SquarefreePoly.t (f j)) *
            algebraMap ℚ (SquarefreePoly M)
              ((List.ofFn fun j : Fin (m + 1) => B_mat J0 v η (f j)).prod x y)) =
        ∑ p : (Fin m → Fin M) × Fin M,
          (∏ j : Fin (m + 1), SquarefreePoly.t (snocFn p.1 p.2 j)) *
            algebraMap ℚ (SquarefreePoly M)
              ((List.ofFn fun j : Fin (m + 1) => B_mat J0 v η (snocFn p.1 p.2 j)).prod x y) := by
      refine Fintype.sum_equiv e _ _ fun f => ?_
      have hf : snocFn (fun j => f j.castSucc) (f (Fin.last m)) = f := e.left_inv f
      simp only [e, Equiv.coe_fn_mk]
      rw [hf]
    rw [hsum, Fintype.sum_prod_type]
    rw [pow_succ, Matrix.mul_apply]
    simp_rw [ih, X_mat, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply,
      Algebra.smul_def, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hprod_t : (∏ j : Fin (m + 1), SquarefreePoly.t (snocFn g i j)) =
        (∏ j : Fin m, SquarefreePoly.t (g j)) * SquarefreePoly.t i := by
      rw [Fin.prod_univ_castSucc]
      simp [snocFn]
    have hprod_B : (List.ofFn fun j : Fin (m + 1) => B_mat J0 v η (snocFn g i j)).prod =
        (List.ofFn fun j : Fin m => B_mat J0 v η (g j)).prod * B_mat J0 v η i := by
      rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton]
      simp [snocFn]
    rw [hprod_t, hprod_B, Matrix.mul_apply, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [map_mul]
    simp_rw [Algebra.algebraMap_self, RingHom.id_apply]
    ring

/-- Lemma `lem:trace`: for `S ⊆ [M]` with `S.card ≥ 1`,
`L S = ((-1)^(k-1) / (2k)) * ∑ w : Fin k ≃ S, trace (∏ j, B (w j))`. -/
theorem trace_formula {s M : ℕ} [LinearOrder (𝔽₂ s)]
    {J0 : Matrix (𝔽₂ s) (𝔽₂ s) ℚ} (hdiag : ∀ x, J0 x x = 0)
    (hskew : ∀ x y, J0 x y = -J0 y x) (hsq : J0 * J0 = -1)
    (heven : Even (Fintype.card (𝔽₂ s)))
    {v : Fin M → 𝔽₂ s} (hv : ∀ i, v i ≠ 0)
    {η : Fin M → (𝔽₂ s →ₗ[ZMod 2] ZMod 2)} (hη : ∀ i, η i (v i) = 1)
    (S : Finset (Fin M)) (hS : 1 ≤ S.card) :
    (SquarefreePoly.log1p (certPoly J0 v η - 1)).coeff S =
      ((-1 : ℚ) ^ (S.card - 1) / (2 * S.card)) *
        ∑ w : Fin S.card ≃ S,
          Matrix.trace (List.ofFn fun j : Fin S.card => B_mat J0 v η (w j)).prod := by
  classical
  have h2 := congrArg (fun f : SquarefreePoly M => f.coeff S)
    (two_smul_log1p_F_eq_trace_log hdiag hskew hsq heven hv hη)
  simp only [SquarefreePoly.smul_coeff, SquarefreePoly.finset_sum_coeff] at h2
  have htr : ∀ m : ℕ, (Matrix.trace ((X_mat J0 v η) ^ m)).coeff S =
      ∑ f : Fin m → Fin M,
        (if Function.Injective f ∧ Finset.univ.image f = S then 1 else 0) *
          Matrix.trace (List.ofFn fun j : Fin m => B_mat J0 v η (f j)).prod := by
    intro m
    simp only [Matrix.trace, Matrix.diag_apply, SquarefreePoly.finset_sum_coeff, X_mat_pow_eq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ => ?_
    simp_rw [mul_comm (∏ j : Fin m, SquarefreePoly.t (f j)), ← Algebra.smul_def,
      SquarefreePoly.smul_coeff, prod_t_coeff_eq f S, Finset.mul_sum,
      mul_comm _ (if Function.Injective f ∧ Finset.univ.image f = S then (1 : ℚ) else 0)]
  have htr_ne : ∀ m : ℕ, m ≠ S.card → (Matrix.trace ((X_mat J0 v η) ^ m)).coeff S = 0 := by
    intro m hm
    rw [htr m]
    refine Finset.sum_eq_zero fun f _ => ?_
    have hnot : ¬(Function.Injective f ∧ Finset.univ.image f = S) := by
      rintro ⟨hinj, himg⟩
      have hcard := Finset.card_image_of_injective Finset.univ hinj
      rw [himg, Finset.card_univ, Fintype.card_fin] at hcard
      exact hm hcard.symm
    simp [hnot]
  have htr_eq : (Matrix.trace ((X_mat J0 v η) ^ S.card)).coeff S =
      ∑ w : Fin S.card ≃ S,
        Matrix.trace (List.ofFn fun j : Fin S.card => B_mat J0 v η (w j)).prod := by
    rw [htr S.card]
    simp_rw [ite_mul, one_mul, zero_mul]
    rw [← Finset.sum_filter]
    let P := fun f : Fin S.card → Fin M => Function.Injective f ∧ Finset.univ.image f = S
    refine Finset.sum_bij (fun f hf =>
        Equiv.ofBijective (fun j => ⟨f j, by
          have := (Finset.mem_filter.mp hf).2.2
          rw [← this]
          exact Finset.mem_image_of_mem f (Finset.mem_univ j)⟩)
          ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun j₁ j₂ h => by
            exact (Finset.mem_filter.mp hf).2.1 (congrArg Subtype.val h), by simp⟩))
      ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro f₁ _ f₂ _ h
      funext j
      exact congrArg Subtype.val (Equiv.congr_fun h j)
    · intro w _
      refine ⟨fun j => (w j).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ⟨fun j₁ j₂ h => w.injective (Subtype.ext h), ?_⟩⟩, ?_⟩
      · ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨j, rfl⟩; exact (w j).2
        · intro hx; exact ⟨w.symm ⟨x, hx⟩, by simp⟩
      · ext j; rfl
    · intro f hf
      simp
  have hmem : S.card ∈ Finset.Icc 1 M :=
    Finset.mem_Icc.mpr ⟨hS, by simpa using Finset.card_le_univ S⟩
  rw [Finset.sum_eq_single S.card
    (fun m _ hm => by simp [htr_ne m hm])
    (fun h => absurd hmem h), htr_eq] at h2
  have h2' : (2 : ℚ) * (SquarefreePoly.log1p (certPoly J0 v η - 1)).coeff S =
      (2 : ℚ) * (((-1 : ℚ) ^ (S.card - 1) / (2 * S.card)) *
        ∑ w : Fin S.card ≃ S,
          Matrix.trace (List.ofFn fun j : Fin S.card => B_mat J0 v η (w j)).prod) := by
    rw [h2]
    have hS0 : (S.card : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hS0]
  exact mul_left_cancel₀ (by norm_num : (2 : ℚ) ≠ 0) h2'

end TraceFormula


end Part1

namespace Part2


open scoped BigOperators Matrix

section SignedTranslations

/-- Sign map $(-1)^c \in \mathbb{Q}$ for $c \in \mathbb{F}_2$. -/
def sgnPow (c : ZMod 2) : ℚ := if c = 0 then 1 else -1

@[local simp]
lemma sgnPow_zero : sgnPow 0 = 1 := rfl

@[local simp]
lemma sgnPow_one : sgnPow 1 = -1 := by decide

lemma sgnPow_add (a b : ZMod 2) : sgnPow (a + b) = sgnPow a * sgnPow b := by
  fin_cases a <;> fin_cases b <;> simp [sgnPow] <;> decide

@[local simp]
lemma sgnPow_sq (a : ZMod 2) : sgnPow a * sgnPow a = 1 := by
  fin_cases a <;> simp [sgnPow] <;> decide

@[local simp]
lemma sgnPow_neg (a : ZMod 2) : sgnPow (-a) = sgnPow a := by
  fin_cases a <;> simp [sgnPow] <;> decide

lemma sgnPow_eq_neg_one_pow (a : ZMod 2) : sgnPow a = (-1 : ℚ) ^ a.val := by
  fin_cases a <;> simp [sgnPow] <;> decide

/-- Signed translation matrix $W(a, \beta)$ on $\mathbb{F}_2^s$ with entries
$W(a, \beta)_{x, y} = (-1)^{\beta(x)}$ if $y = x + a$ and $0$ otherwise. -/
def W (s : ℕ) (a : 𝔽₂ s) (β : 𝔽₂ s →ₗ[ZMod 2] ZMod 2) :
    Matrix (𝔽₂ s) (𝔽₂ s) ℚ :=
  fun x y => if y = x + a then sgnPow (β x) else 0

lemma W_apply (s : ℕ) (a : 𝔽₂ s) (β : 𝔽₂ s →ₗ[ZMod 2] ZMod 2) (x y : 𝔽₂ s) :
    W s a β x y = if y = x + a then sgnPow (β x) else 0 := rfl

lemma W_zero (s : ℕ) : W s 0 0 = 1 := by
  ext x y
  simp [W, Matrix.one_apply, eq_comm]

lemma W_diag_zero {s : ℕ} {a : 𝔽₂ s} (ha : a ≠ 0) (β : 𝔽₂ s →ₗ[ZMod 2] ZMod 2)
    (x : 𝔽₂ s) : W s a β x x = 0 := by
  simp only [W, ite_eq_right_iff]
  intro h
  exfalso
  apply ha
  have h' : x + a = x + 0 := by rw [add_zero]; exact h.symm
  exact add_left_cancel h'

private lemma f2_add_self {s : ℕ} (a : 𝔽₂ s) : a + a = 0 := by
  ext i
  have h : (2 : ZMod 2) = 0 := rfl
  rw [Pi.add_apply, Pi.zero_apply, ← two_smul (ZMod 2) (a i), smul_eq_mul, h, zero_mul]

lemma W_skew {s : ℕ} {a : 𝔽₂ s} {β : 𝔽₂ s →ₗ[ZMod 2] ZMod 2} (hβ : β a = 1) :
    (W s a β)ᵀ = - W s a β := by
  ext x y
  simp only [Matrix.transpose_apply, Matrix.neg_apply, W]
  have hiff : x = y + a ↔ y = x + a := by
    constructor <;> intro h
    · rw [h, add_assoc, f2_add_self, add_zero]
    · rw [h, add_assoc, f2_add_self, add_zero]
  by_cases hy : y = x + a
  · have hx : x = y + a := hiff.mpr hy
    rw [if_pos hx, if_pos hy, hy, map_add, hβ, sgnPow_add, sgnPow_one]
    ring
  · have hx : x ≠ y + a := mt hiff.mp hy
    rw [if_neg hx, if_neg hy, neg_zero]

/-- Symplectic/bilinear form on $\mathbb{F}_2^s \times (\mathbb{F}_2^s)^*$ given by
$\langle (a, \beta), (c, \gamma) \rangle = \beta(c) + \gamma(a)$. -/
def form {s : ℕ} (κ κ' : 𝔽₂ s × (𝔽₂ s →ₗ[ZMod 2] ZMod 2)) : ZMod 2 :=
  κ.2 κ'.1 + κ'.2 κ.1

lemma form_symm {s : ℕ} (κ κ' : 𝔽₂ s × (𝔽₂ s →ₗ[ZMod 2] ZMod 2)) :
    form κ κ' = form κ' κ :=
  add_comm _ _

lemma form_self {s : ℕ} (κ : 𝔽₂ s × (𝔽₂ s →ₗ[ZMod 2] ZMod 2)) :
    form κ κ = 0 := by
  simp only [form]
  generalize κ.2 κ.1 = y
  fin_cases y <;> decide

lemma form_add_left {s : ℕ} (κ₁ κ₂ κ' : 𝔽₂ s × (𝔽₂ s →ₗ[ZMod 2] ZMod 2)) :
    form (κ₁ + κ₂) κ' = form κ₁ κ' + form κ₂ κ' := by
  simp only [form, Prod.fst_add, Prod.snd_add, LinearMap.add_apply, map_add]
  ring

lemma form_add_right {s : ℕ} (κ κ₁' κ₂' : 𝔽₂ s × (𝔽₂ s →ₗ[ZMod 2] ZMod 2)) :
    form κ (κ₁' + κ₂') = form κ κ₁' + form κ κ₂' := by
  simp only [form, Prod.fst_add, Prod.snd_add, LinearMap.add_apply, map_add]
  ring

lemma form_smul_left {s : ℕ} (r : ZMod 2)
    (κ κ' : 𝔽₂ s × (𝔽₂ s →ₗ[ZMod 2] ZMod 2)) :
    form (r • κ) κ' = r * form κ κ' := by
  simp only [form, Prod.smul_fst, Prod.smul_snd, LinearMap.smul_apply, smul_eq_mul, map_smul]
  ring

lemma form_smul_right {s : ℕ} (r : ZMod 2)
    (κ κ' : 𝔽₂ s × (𝔽₂ s →ₗ[ZMod 2] ZMod 2)) :
    form κ (r • κ') = r * form κ κ' := by
  simp only [form, Prod.smul_fst, Prod.smul_snd, LinearMap.smul_apply, smul_eq_mul, map_smul]
  ring

/-- Lemma `lem:calculus` (i): product of two signed translations. -/
lemma W_mul (s : ℕ) (a c : 𝔽₂ s) (β γ : 𝔽₂ s →ₗ[ZMod 2] ZMod 2) :
    W s a β * W s c γ = (sgnPow (γ a)) • W s (a + c) (β + γ) := by
  ext x y
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, W]
  have hsum : (∑ z : 𝔽₂ s, (if z = x + a then sgnPow (β x) else 0) *
      (if y = z + c then sgnPow (γ z) else 0)) =
      if y = (x + a) + c then sgnPow (β x) * sgnPow (γ (x + a)) else 0 := by
    rw [Finset.sum_eq_single (x + a)]
    · simp
    · intro z _ hz
      simp [hz]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  rw [hsum, add_assoc]
  by_cases hy : y = x + (a + c)
  · rw [if_pos hy, if_pos hy, map_add, sgnPow_add, LinearMap.add_apply, sgnPow_add]
    ring
  · rw [if_neg hy, if_neg hy, mul_zero]

/-- Lemma `lem:calculus` (ii): commutation relation for scaled signed translations. -/
lemma W_comm (s : ℕ) (c1 c2 : ℚ) (a c : 𝔽₂ s) (β γ : 𝔽₂ s →ₗ[ZMod 2] ZMod 2) :
    (c1 • W s a β) * (c2 • W s c γ) =
      (sgnPow (form (a, β) (c, γ))) • ((c2 • W s c γ) * (c1 • W s a β)) := by
  rw [Matrix.smul_mul, Matrix.mul_smul, W_mul, Matrix.smul_mul, Matrix.mul_smul, W_mul]
  rw [add_comm c a, add_comm γ β]
  simp only [smul_smul, form]
  congr 1
  rw [sgnPow_add]
  calc
    c1 * (c2 * sgnPow (γ a))
        = sgnPow (γ a) * (sgnPow (β c) * sgnPow (β c)) * (c2 * c1) := by
          rw [sgnPow_sq, mul_one]; ring
    _ = sgnPow (β c) * sgnPow (γ a) * (c2 * (c1 * sgnPow (β c))) := by ring

/-- Lemma `lem:calculus` (iii): trace of a signed translation. -/
lemma W_trace (s : ℕ) (a : 𝔽₂ s) (β : 𝔽₂ s →ₗ[ZMod 2] ZMod 2) :
    (W s a β).trace = if a = 0 ∧ β = 0 then (2 ^ s : ℚ) else 0 := by
  by_cases ha : a = 0
  · subst ha
    by_cases hβ : β = 0
    · subst hβ
      rw [if_pos ⟨rfl, rfl⟩, W_zero, Matrix.trace_one]
      simp [ZMod.card]
    · rw [if_neg (by simp [hβ])]
      have hex : ∃ x₀ : 𝔽₂ s, β x₀ ≠ 0 := by
        by_contra h
        push Not at h
        apply hβ
        apply LinearMap.ext
        intro x
        exact h x
      rcases hex with ⟨x₀, hx₀⟩
      have hx₀_one : β x₀ = 1 := by
        generalize hy : β x₀ = y at hx₀
        fin_cases y
        · exact absurd rfl hx₀
        · rfl
      have htr : (W s 0 β).trace = ∑ x : 𝔽₂ s, sgnPow (β x) := by
        simp [Matrix.trace, W]
      have hneg : ∑ x : 𝔽₂ s, sgnPow (β x) = - ∑ x : 𝔽₂ s, sgnPow (β x) := by
        calc
          ∑ x : 𝔽₂ s, sgnPow (β x)
              = ∑ x : 𝔽₂ s, sgnPow (β (x + x₀)) := by
                exact (Fintype.sum_equiv (Equiv.addRight x₀) _ _ fun _ => rfl).symm
          _ = ∑ x : 𝔽₂ s, - sgnPow (β x) := by
                refine Finset.sum_congr rfl fun x _ => ?_
                rw [map_add, hx₀_one, sgnPow_add, sgnPow_one, mul_neg_one]
          _ = - ∑ x : 𝔽₂ s, sgnPow (β x) := by rw [Finset.sum_neg_distrib]
      rw [htr]
      linarith
  · rw [if_neg (by simp [ha]), Matrix.trace]
    simp only [Matrix.diag_apply]
    exact Finset.sum_eq_zero fun x _ => W_diag_zero ha β x

end SignedTranslations

section EvenFlag

lemma finrank_f2 (s : ℕ) : Module.finrank (ZMod 2) (𝔽₂ s) = s := by
  simp

lemma card_quotient_f2 {s : ℕ} (K : Submodule (ZMod 2) (𝔽₂ s)) :
    Fintype.card (𝔽₂ s ⧸ K) = 2 ^ (Module.finrank (ZMod 2) (𝔽₂ s ⧸ K)) := by
  have h := Module.card_eq_pow_finrank (K := ZMod 2) (V := 𝔽₂ s ⧸ K)
  simpa [ZMod.card] using h

lemma exists_even_coset {s : ℕ} (hs : 2 ≤ s)
    (v : Fin (2 ^ (s - 1)) → 𝔽₂ s)
    (j : ℕ) (hj : j < s) (K : Submodule (ZMod 2) (𝔽₂ s))
    (hdim : Module.finrank (ZMod 2) K = j)
    (heven : open Classical in Even (Finset.univ.filter fun i => v i ∈ K).card) :
    ∃ x : 𝔽₂ s, x ∉ K ∧
      open Classical in
      Even (Finset.univ.filter fun i => v i ∈ K ⊔ Submodule.span (ZMod 2) {x}).card := by
  classical
  let S : Finset (Fin (2 ^ (s - 1))) := Finset.univ.filter fun i => v i ∉ K
  have hS_add : (Finset.univ.filter fun i => v i ∈ K).card + S.card = 2 ^ (s - 1) := by
    have hunion : (Finset.univ.filter fun i => v i ∈ K) ∪ S = Finset.univ := by
      ext i
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, S]
      tauto
    have hdisj : Disjoint (Finset.univ.filter fun i => v i ∈ K) S := by
      rw [Finset.disjoint_left]
      intro i hi₁ hi₂
      simp only [Finset.mem_filter, S] at hi₁ hi₂
      exact hi₂.2 hi₁.2
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hM_even : Even (2 ^ (s - 1)) := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (Nat.sub_pos_of_lt hs)
    rw [hk, pow_succ, mul_comm]
    exact even_two_mul _
  have hS_even : Even S.card := by
    rcases heven with ⟨a, ha⟩
    rcases hM_even with ⟨b, hb⟩
    refine ⟨b - a, ?_⟩
    omega
  let Q := 𝔽₂ s ⧸ K
  have hdimQ : Module.finrank (ZMod 2) Q = s - j := by
    change Module.finrank (ZMod 2) (𝔽₂ s ⧸ K) = s - j
    have h := Submodule.finrank_quotient_add_finrank K
    rw [hdim, finrank_f2] at h
    omega
  have hcardQ : Fintype.card Q = 2 ^ (s - j) := by
    rw [card_quotient_f2 K, hdimQ]
  let nzQ : Finset Q := Finset.univ.erase 0
  have hnzQ_card : nzQ.card = 2 ^ (s - j) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcardQ]
  have hnzQ_odd : Odd nzQ.card := by
    rw [hnzQ_card]
    have hpos : 1 ≤ s - j := Nat.sub_pos_of_lt hj
    have hev : Even (2 ^ (s - j)) := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hpos
      rw [hk, pow_succ, mul_comm]
      exact even_two_mul _
    rcases hev with ⟨m, hm⟩
    have hm_pos : 1 ≤ m := by
      have : 0 < 2 ^ (s - j) := pow_pos (by decide) _
      omega
    refine ⟨m - 1, ?_⟩
    omega
  have hpart : S.card = ∑ q ∈ nzQ, (S.filter fun i => K.mkQ (v i) = q).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext i
      simp only [Finset.mem_biUnion, Finset.mem_filter, nzQ, Finset.mem_erase,
        Finset.mem_univ, and_true, S]
      constructor
      · intro hi
        refine ⟨K.mkQ (v i), ?_, hi, rfl⟩
        intro hzero
        exact hi.2 ((Submodule.Quotient.mk_eq_zero K).mp hzero)
      · rintro ⟨q, _, hi, _⟩
        exact hi
    · intro q₁ _ q₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro i hi₁ hi₂
      simp only [Finset.mem_filter] at hi₁ hi₂
      exact hne (hi₁.2.symm.trans hi₂.2)
  have hex_q : ∃ q ∈ nzQ, Even (S.filter fun i => K.mkQ (v i) = q).card := by
    by_contra hnone
    push Not at hnone
    have hmod : S.card % 2 = (∑ _q ∈ nzQ, 1) % 2 := by
      rw [hpart, Finset.sum_nat_mod]
      have hsum : (∑ q ∈ nzQ, (S.filter fun i => K.mkQ (v i) = q).card % 2) =
          ∑ _q ∈ nzQ, 1 := by
        refine Finset.sum_congr rfl fun q hq => ?_
        exact Nat.odd_iff.mp (Nat.not_even_iff_odd.mp (hnone q hq))
      rw [hsum, Finset.sum_nat_mod]
    rw [Finset.sum_const, smul_eq_mul, mul_one] at hmod
    rw [Nat.even_iff.mp hS_even, Nat.odd_iff.mp hnzQ_odd] at hmod
    omega
  rcases hex_q with ⟨q₀, hq₀_mem, hq₀_even⟩
  obtain ⟨x, hx_eq⟩ := Submodule.Quotient.mk_surjective K q₀
  have hx_not : x ∉ K := by
    intro hxK
    have hq0 : q₀ = 0 := by
      rw [← hx_eq]
      exact (Submodule.Quotient.mk_eq_zero K).mpr hxK
    exact (Finset.mem_erase.mp hq₀_mem).1 hq0
  refine ⟨x, hx_not, ?_⟩
  let K' := K ⊔ Submodule.span (ZMod 2) {x}
  have hmem_K' : ∀ u : 𝔽₂ s, u ∈ K' ↔ u ∈ K ∨ K.mkQ u = q₀ := by
    intro u
    rw [Submodule.mem_sup]
    constructor
    · rintro ⟨k, hk, y, hy, rfl⟩
      rw [Submodule.mem_span_singleton] at hy
      rcases hy with ⟨c, rfl⟩
      by_cases hc : c = 0
      · subst hc; left; simpa using hk
      · have hc1 : c = 1 := by
          generalize hy : c = y at hc
          fin_cases y
          · exact absurd rfl hc
          · rfl
        subst hc1
        right
        simp only [one_smul, map_add, Submodule.mkQ_apply,
          (Submodule.Quotient.mk_eq_zero K).mpr hk, zero_add]
        exact hx_eq
    · rintro (hu | hq)
      · exact ⟨u, hu, 0, Submodule.zero_mem _, add_zero u⟩
      · have hsub : u - x ∈ K := by
          rw [← Submodule.Quotient.mk_eq_zero K, Submodule.Quotient.mk_sub]
          change K.mkQ u - K.mkQ x = 0
          rw [hq, ← hx_eq, ← Submodule.mkQ_apply, sub_self]
        refine ⟨u - x, hsub, x, Submodule.subset_span (Set.mem_singleton x), ?_⟩
        abel
  have hfilter : (Finset.univ.filter fun i => v i ∈ K') =
      (Finset.univ.filter fun i => v i ∈ K) ∪
        (S.filter fun i => K.mkQ (v i) = q₀) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and, S]
    rw [hmem_K']
    tauto
  have hdisj : Disjoint (Finset.univ.filter fun i => v i ∈ K)
      (S.filter fun i => K.mkQ (v i) = q₀) := by
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    simp only [Finset.mem_filter, S] at hi₁ hi₂
    exact hi₂.1.2 hi₁.2
  rw [hfilter, Finset.card_union_of_disjoint hdisj]
  exact heven.add hq₀_even

lemma finrank_sup_span_singleton {s : ℕ} (K : Submodule (ZMod 2) (𝔽₂ s))
    {x : 𝔽₂ s} (hx : x ∉ K) :
    Module.finrank (ZMod 2) ↥(K ⊔ Submodule.span (ZMod 2) {x}) =
      Module.finrank (ZMod 2) K + 1 := by
  have hx0 : x ≠ 0 := fun h => hx (h ▸ K.zero_mem)
  have hinf : K ⊓ Submodule.span (ZMod 2) {x} = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro y hy
    obtain ⟨hyK, hyspan⟩ := Submodule.mem_inf.mp hy
    rw [Submodule.mem_span_singleton] at hyspan
    rcases hyspan with ⟨c, rfl⟩
    by_cases hc : c = 0
    · subst hc; simp
    · have hc1 : c = 1 := by
        generalize hy : c = y at hc
        fin_cases y
        · exact absurd rfl hc
        · rfl
      subst hc1; exfalso; apply hx; simpa using hyK
  have hspan_dim : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {x}) = 1 :=
    finrank_span_singleton hx0
  have h := Submodule.finrank_sup_add_finrank_inf_eq K (Submodule.span (ZMod 2) {x})
  rw [hinf, finrank_bot, add_zero, hspan_dim] at h
  exact h

noncomputable def evenFlagStep {s : ℕ} (hs : 2 ≤ s)
    (v : Fin (2 ^ (s - 1)) → 𝔽₂ s)
    (j : ℕ) (hj : j < s)
    (K : { K : Submodule (ZMod 2) (𝔽₂ s) //
      Module.finrank (ZMod 2) K = j ∧
      open Classical in Even (Finset.univ.filter fun i => v i ∈ K).card }) :
    { K' : Submodule (ZMod 2) (𝔽₂ s) //
      K.1 ≤ K' ∧ Module.finrank (ZMod 2) K' = j + 1 ∧
      open Classical in Even (Finset.univ.filter fun i => v i ∈ K').card } :=
  let h := exists_even_coset hs v j hj K.1 K.2.1 K.2.2
  let x := Classical.choose h
  let hx := Classical.choose_spec h
  ⟨K.1 ⊔ Submodule.span (ZMod 2) {x}, le_sup_left,
    by rw [finrank_sup_span_singleton K.1 hx.1, K.2.1], hx.2⟩

noncomputable def evenFlagRec {s : ℕ} (hs : 2 ≤ s)
    (v : Fin (2 ^ (s - 1)) → 𝔽₂ s) (hv_nonzero : ∀ i, v i ≠ 0) :
    (j : ℕ) → j ≤ s → { K : Submodule (ZMod 2) (𝔽₂ s) //
      Module.finrank (ZMod 2) K = j ∧
      open Classical in Even (Finset.univ.filter fun i => v i ∈ K).card }
  | 0, _ => ⟨⊥, finrank_bot _ _, by
      classical
      have hempty :
          (Finset.univ.filter fun i => v i ∈ (⊥ : Submodule (ZMod 2) (𝔽₂ s))) = ∅ := by
        ext i
        simp [Submodule.mem_bot, hv_nonzero i]
      rw [hempty, Finset.card_empty]
      exact ⟨0, rfl⟩⟩
  | j + 1, hj =>
    let prev := evenFlagRec hs v hv_nonzero j (Nat.le_of_succ_le hj)
    let step := evenFlagStep hs v j (Nat.lt_of_succ_le hj) prev
    ⟨step.1, step.2.2.1, step.2.2.2⟩

/-- An even flag $H_0 \subset H_1 \subset \dots \subset H_s$ of $\mathbb{F}_2^s$
for a list of nonzero vectors $v : \mathrm{Fin}(2^{s-1}) \to \mathbb{F}_2^s$. -/
noncomputable def evenFlag {s : ℕ} (hs : 2 ≤ s)
    (v : Fin (2 ^ (s - 1)) → 𝔽₂ s) (hv_nonzero : ∀ i, v i ≠ 0) :
    Fin (s + 1) → Submodule (ZMod 2) (𝔽₂ s) :=
  fun j => (evenFlagRec hs v hv_nonzero j.1 (Nat.le_of_lt_succ j.2)).1

lemma evenFlag_zero {s : ℕ} (hs : 2 ≤ s)
    (v : Fin (2 ^ (s - 1)) → 𝔽₂ s) (hv_nonzero : ∀ i, v i ≠ 0) :
    evenFlag hs v hv_nonzero 0 = ⊥ := rfl

lemma evenFlag_finrank {s : ℕ} (hs : 2 ≤ s)
    (v : Fin (2 ^ (s - 1)) → 𝔽₂ s) (hv_nonzero : ∀ i, v i ≠ 0)
    (j : Fin (s + 1)) :
    Module.finrank (ZMod 2) (evenFlag hs v hv_nonzero j) = j.1 :=
  (evenFlagRec hs v hv_nonzero j.1 (Nat.le_of_lt_succ j.2)).2.1

lemma evenFlag_top {s : ℕ} (hs : 2 ≤ s)
    (v : Fin (2 ^ (s - 1)) → 𝔽₂ s) (hv_nonzero : ∀ i, v i ≠ 0) :
    evenFlag hs v hv_nonzero (Fin.last s) = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  rw [evenFlag_finrank, Fin.val_last, finrank_f2]

lemma evenFlag_step_le {s : ℕ} (hs : 2 ≤ s)
    (v : Fin (2 ^ (s - 1)) → 𝔽₂ s) (hv_nonzero : ∀ i, v i ≠ 0)
    (j : Fin s) :
    evenFlag hs v hv_nonzero j.castSucc ≤ evenFlag hs v hv_nonzero j.succ := by
  show (evenFlagRec hs v hv_nonzero j.1 (Nat.le_of_lt_succ j.castSucc.2)).1 ≤
    (evenFlagRec hs v hv_nonzero (j.1 + 1) (Nat.le_of_lt_succ j.succ.2)).1
  exact (evenFlagStep hs v j.1 j.2
    (evenFlagRec hs v hv_nonzero j.1 (Nat.le_of_succ_le j.2))).2.1

lemma evenFlag_monotone {s : ℕ} (hs : 2 ≤ s)
    (v : Fin (2 ^ (s - 1)) → 𝔽₂ s) (hv_nonzero : ∀ i, v i ≠ 0) :
    Monotone (evenFlag hs v hv_nonzero) := by
  intro i j hij
  have h : ∀ d : ℕ, ∀ a : Fin (s + 1), (ha : a.1 + d ≤ s) →
      evenFlag hs v hv_nonzero a ≤
        evenFlag hs v hv_nonzero ⟨a.1 + d, Nat.lt_succ_of_le ha⟩ := by
    intro d
    induction d with
    | zero => intro a _; simp
    | succ d ih =>
      intro a ha
      have hlt : a.1 + d < s := by omega
      have h1 := ih a (Nat.le_of_succ_le ha)
      have h2 := evenFlag_step_le hs v hv_nonzero ⟨a.1 + d, hlt⟩
      exact h1.trans h2
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Fin.le_def.mp hij)
  have hle : i.1 + d ≤ s := by
    have := j.2
    omega
  have hres := h d i hle
  have heq : (⟨i.1 + d, Nat.lt_succ_of_le hle⟩ : Fin (s + 1)) = j := by
    ext; exact hd.symm
  rwa [heq] at hres

open Classical in
lemma evenFlag_even {s : ℕ} (hs : 2 ≤ s)
    (v : Fin (2 ^ (s - 1)) → 𝔽₂ s) (hv_nonzero : ∀ i, v i ≠ 0)
    (j : Fin (s + 1)) :
    Even (Finset.univ.filter fun i => v i ∈ evenFlag hs v hv_nonzero j).card :=
  (evenFlagRec hs v hv_nonzero j.1 (Nat.le_of_lt_succ j.2)).2.2

/-- Given any flag `H` with `H 0 = ⊥`, `H.castSucc ≤ H.succ`, and `finrank (H j) = j`,
we can extract an adapted basis `e : Basis (Fin s) (ZMod 2) (𝔽₂ s)` with
`e j ∈ H j.succ` and `e j ∉ H j.castSucc`. -/
lemma exists_in_layer {s : ℕ} (H : Fin (s + 1) → Submodule (ZMod 2) (𝔽₂ s))
    (hstep : ∀ j : Fin s, H j.castSucc ≤ H j.succ)
    (hdim : ∀ j : Fin (s + 1), Module.finrank (ZMod 2) (H j) = j.1)
    (j : Fin s) :
    ∃ x : 𝔽₂ s, x ∈ H j.succ ∧ x ∉ H j.castSucc := by
  by_contra h
  push Not at h
  have heq : H j.succ = H j.castSucc := le_antisymm h (hstep j)
  have hd := congrArg (fun M : Submodule (ZMod 2) (𝔽₂ s) => Module.finrank (ZMod 2) M) heq
  rw [hdim j.succ, hdim j.castSucc] at hd
  simp only [Fin.val_succ, Fin.val_castSucc] at hd
  omega

/-- Adapted vector family for an even flag. -/
noncomputable def flagVecs {s : ℕ} (hs : 2 ≤ s)
    (v : Fin (2 ^ (s - 1)) → 𝔽₂ s) (hv_nonzero : ∀ i, v i ≠ 0) :
    Fin s → 𝔽₂ s :=
  fun j => Classical.choose
    (exists_in_layer (evenFlag hs v hv_nonzero)
      (evenFlag_step_le hs v hv_nonzero) (evenFlag_finrank hs v hv_nonzero) j)

lemma flagVecs_mem {s : ℕ} (hs : 2 ≤ s)
    (v : Fin (2 ^ (s - 1)) → 𝔽₂ s) (hv_nonzero : ∀ i, v i ≠ 0) (j : Fin s) :
    flagVecs hs v hv_nonzero j ∈ evenFlag hs v hv_nonzero j.succ :=
  (Classical.choose_spec
    (exists_in_layer (evenFlag hs v hv_nonzero)
      (evenFlag_step_le hs v hv_nonzero) (evenFlag_finrank hs v hv_nonzero) j)).1

lemma flagVecs_not_mem {s : ℕ} (hs : 2 ≤ s)
    (v : Fin (2 ^ (s - 1)) → 𝔽₂ s) (hv_nonzero : ∀ i, v i ≠ 0) (j : Fin s) :
    flagVecs hs v hv_nonzero j ∉ evenFlag hs v hv_nonzero j.castSucc :=
  (Classical.choose_spec
    (exists_in_layer (evenFlag hs v hv_nonzero)
      (evenFlag_step_le hs v hv_nonzero) (evenFlag_finrank hs v hv_nonzero) j)).2

lemma flagVecs_linearIndependent {s : ℕ} (hs : 2 ≤ s)
    (v : Fin (2 ^ (s - 1)) → 𝔽₂ s) (hv_nonzero : ∀ i, v i ≠ 0) :
    LinearIndependent (ZMod 2) (flagVecs hs v hv_nonzero) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc
  by_contra hne
  push Not at hne
  let T : Finset (Fin s) := Finset.univ.filter fun j => c j ≠ 0
  have hT : T.Nonempty := by
    rcases hne with ⟨j, hj⟩
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  let m := T.max' hT
  have hm_mem : m ∈ T := Finset.max'_mem T hT
  have hcm : c m = 1 := by
    have hcm_ne := (Finset.mem_filter.mp hm_mem).2
    generalize hy : c m = y at hcm_ne
    fin_cases y
    · exact absurd rfl hcm_ne
    · rfl
  have hrest : ∀ j : Fin s, j ≠ m →
      c j • flagVecs hs v hv_nonzero j ∈ evenFlag hs v hv_nonzero m.castSucc := by
    intro j hjm
    by_cases hj_lt : j < m
    · apply Submodule.smul_mem
      apply evenFlag_monotone hs v hv_nonzero
      · show j.succ ≤ m.castSucc
        exact Fin.le_def.mpr hj_lt
      · exact flagVecs_mem hs v hv_nonzero j
    · have hm_lt : m < j := lt_of_le_of_ne (not_lt.mp hj_lt) hjm.symm
      have hj_zero : c j = 0 := by
        by_contra hcj
        have hle := Finset.le_max' T j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hcj⟩)
        exact absurd hm_lt (not_lt.mpr hle)
      rw [hj_zero, zero_smul]
      exact Submodule.zero_mem _
  have hsum_mem : (∑ j ∈ Finset.univ.erase m, c j • flagVecs hs v hv_nonzero j) ∈
      evenFlag hs v hv_nonzero m.castSucc :=
    Submodule.sum_mem _ fun j hj => hrest j (Finset.mem_erase.mp hj).1
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun j => c j • flagVecs hs v hv_nonzero j) (Finset.mem_univ m)
  rw [hc, hcm, one_smul] at hsplit
  have heq : flagVecs hs v hv_nonzero m =
      - ∑ j ∈ Finset.univ.erase m, c j • flagVecs hs v hv_nonzero j :=
    eq_neg_of_add_eq_zero_left hsplit
  apply flagVecs_not_mem hs v hv_nonzero m
  rw [heq]
  exact Submodule.neg_mem _ hsum_mem

/-- Basis of $\mathbb{F}_2^s$ adapted to the even flag `evenFlag hs v hv_nonzero`. -/
noncomputable def adaptedBasis {s : ℕ} (hs : 2 ≤ s)
    (v : Fin (2 ^ (s - 1)) → 𝔽₂ s) (hv_nonzero : ∀ i, v i ≠ 0) :
    Module.Basis (Fin s) (ZMod 2) (𝔽₂ s) :=
  letI : Nonempty (Fin s) := ⟨⟨0, by omega⟩⟩
  basisOfLinearIndependentOfCardEqFinrank
    (flagVecs_linearIndependent hs v hv_nonzero)
    (by simp)

lemma adaptedBasis_apply {s : ℕ} (hs : 2 ≤ s)
    (v : Fin (2 ^ (s - 1)) → 𝔽₂ s) (hv_nonzero : ∀ i, v i ≠ 0) (j : Fin s) :
    adaptedBasis hs v hv_nonzero j = flagVecs hs v hv_nonzero j := by
  let _ : Nonempty (Fin s) := ⟨⟨0, by omega⟩⟩
  rw [adaptedBasis, coe_basisOfLinearIndependentOfCardEqFinrank]

/-- Dual functionals $e_j^* \in (\mathbb{F}_2^s)^*$ of the adapted basis. -/
noncomputable def adaptedDual {s : ℕ} (hs : 2 ≤ s)
    (v : Fin (2 ^ (s - 1)) → 𝔽₂ s) (hv_nonzero : ∀ i, v i ≠ 0)
    (j : Fin s) : 𝔽₂ s →ₗ[ZMod 2] ZMod 2 :=
  (adaptedBasis hs v hv_nonzero).coord j

lemma evenFlag_eq_span {s : ℕ} (hs : 2 ≤ s)
    (v : Fin (2 ^ (s - 1)) → 𝔽₂ s) (hv_nonzero : ∀ i, v i ≠ 0)
    (j : Fin (s + 1)) :
    evenFlag hs v hv_nonzero j =
      Submodule.span (ZMod 2)
        ((adaptedBasis hs v hv_nonzero) '' {i : Fin s | i.1 < j.1}) := by
  classical
  symm
  apply Submodule.eq_of_le_of_finrank_eq
  · rw [Submodule.span_le]
    rintro x ⟨i, hi, rfl⟩
    rw [adaptedBasis_apply]
    apply evenFlag_monotone hs v hv_nonzero (show i.succ ≤ j from Fin.le_def.mpr hi)
    exact flagVecs_mem hs v hv_nonzero i
  · rw [evenFlag_finrank]
    have hli := (adaptedBasis hs v hv_nonzero).linearIndependent.comp
      (Subtype.val : {i : Fin s | i.1 < j.1} → Fin s) Subtype.val_injective
    have hsp : Submodule.span (ZMod 2)
        ((adaptedBasis hs v hv_nonzero) '' {i : Fin s | i.1 < j.1}) =
        Submodule.span (ZMod 2)
          (Set.range (adaptedBasis hs v hv_nonzero ∘
            (Subtype.val : {i : Fin s | i.1 < j.1} → Fin s))) := by
      congr 1; ext x; simp
    rw [hsp, finrank_span_eq_card hli, Fintype.card_subtype]
    have hj_le : j.1 ≤ s := Nat.le_of_lt_succ j.2
    have hbij : (Finset.univ.filter fun i : Fin s => i.1 < j.1).card = j.1 := by
      have hmap : (Finset.univ : Finset (Fin j.1)).map
          ⟨fun x : Fin j.1 => Fin.castLE hj_le x,
            fun a b h => Fin.ext (by simpa using Fin.ext_iff.mp h)⟩ =
          Finset.univ.filter fun i : Fin s => i.1 < j.1 := by
        ext x
        simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter]
        constructor
        · rintro ⟨y, rfl⟩; exact y.2
        · intro hx; exact ⟨⟨x.1, hx⟩, Fin.ext rfl⟩
      rw [← hmap, Finset.card_map, Finset.card_fin]
    exact hbij

lemma mem_evenFlag_iff_dual {s : ℕ} (hs : 2 ≤ s)
    (v : Fin (2 ^ (s - 1)) → 𝔽₂ s) (hv_nonzero : ∀ i, v i ≠ 0)
    (j : Fin (s + 1)) (u : 𝔽₂ s) :
    u ∈ evenFlag hs v hv_nonzero j ↔
      ∀ m : Fin s, j.1 ≤ m.1 → adaptedDual hs v hv_nonzero m u = 0 := by
  let e := adaptedBasis hs v hv_nonzero
  have hu_repr : u = ∑ i : Fin s, e.equivFun u i • e i := (e.sum_equivFun u).symm
  constructor
  · intro hu m hm
    rw [evenFlag_eq_span hs v hv_nonzero j] at hu
    have hsp : Submodule.span (ZMod 2) (e '' {i : Fin s | i.1 < j.1}) =
        Submodule.span (ZMod 2) (Set.range fun i : {i : Fin s | i.1 < j.1} => e i.1) := by
      congr 1; ext x; simp
    rw [hsp, Finsupp.mem_span_range_iff_exists_finsupp] at hu
    rcases hu with ⟨c, hc⟩
    rw [← hc]
    simp only [adaptedDual, map_finsuppSum, map_smul, smul_eq_mul]
    apply Finset.sum_eq_zero
    intro i _
    have hne : m ≠ i.1 := fun h => by
      have hi : i.1.1 < j.1 := i.2
      rw [← h] at hi
      omega
    dsimp only
    rw [Module.Basis.coord_apply, e.repr_self, Finsupp.single_apply, if_neg (Ne.symm hne), mul_zero]
  · intro hzero
    rw [evenFlag_eq_span hs v hv_nonzero j, hu_repr]
    apply Submodule.sum_mem
    intro i _
    by_cases hi : i.1 < j.1
    · apply Submodule.smul_mem
      exact Submodule.subset_span ⟨i, hi, rfl⟩
    · have hle : j.1 ≤ i.1 := not_lt.mp hi
      rw [show e.equivFun u i = adaptedDual hs v hv_nonzero i u from rfl, hzero i hle, zero_smul]
      exact Submodule.zero_mem _

private lemma exists_dual_ne_zero {s : ℕ} (hs : 2 ≤ s)
    (v : Fin (2 ^ (s - 1)) → 𝔽₂ s) (hv_nonzero : ∀ i, v i ≠ 0)
    {u : 𝔽₂ s} (hu : u ≠ 0) :
    ∃ j : Fin s, adaptedDual hs v hv_nonzero j u ≠ 0 := by
  by_contra h
  push Not at h
  apply hu
  have hu_repr : (∑ j : Fin s, adaptedDual hs v hv_nonzero j u •
      adaptedBasis hs v hv_nonzero j) = u :=
    (adaptedBasis hs v hv_nonzero).sum_equivFun u
  rw [← hu_repr]
  exact Finset.sum_eq_zero fun j _ => by
    rw [h j, zero_smul]

/-- Height of a nonzero vector $u \in \mathbb{F}_2^s$ with respect to the adapted basis:
the largest index $j$ with $e_j^*(u) \ne 0$. -/
noncomputable def height {s : ℕ} (hs : 2 ≤ s)
    (v : Fin (2 ^ (s - 1)) → 𝔽₂ s) (hv_nonzero : ∀ i, v i ≠ 0)
    (u : 𝔽₂ s) (hu : u ≠ 0) : Fin s :=
  open Classical in
  (Finset.univ.filter fun j : Fin s => adaptedDual hs v hv_nonzero j u ≠ 0).max'
    (by
      rcases exists_dual_ne_zero hs v hv_nonzero hu with ⟨j, hj⟩
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩)

lemma adaptedDual_height {s : ℕ} (hs : 2 ≤ s)
    (v : Fin (2 ^ (s - 1)) → 𝔽₂ s) (hv_nonzero : ∀ i, v i ≠ 0)
    (u : 𝔽₂ s) (hu : u ≠ 0) :
    adaptedDual hs v hv_nonzero (height hs v hv_nonzero u hu) u = 1 := by
  classical
  have hmem := Finset.max'_mem
    (Finset.univ.filter fun j : Fin s => adaptedDual hs v hv_nonzero j u ≠ 0)
    (by
      rcases exists_dual_ne_zero hs v hv_nonzero hu with ⟨j, hj⟩
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩)
  have hne : adaptedDual hs v hv_nonzero (height hs v hv_nonzero u hu) u ≠ 0 :=
    (Finset.mem_filter.mp hmem).2
  generalize hy : adaptedDual hs v hv_nonzero (height hs v hv_nonzero u hu) u = y at hne
  fin_cases y
  · exact absurd rfl hne
  · rfl

/-- Equation `eq:vanish`: $e_m^*(u) = 0$ whenever $m > h(u)$. -/
lemma adaptedDual_vanish_gt {s : ℕ} (hs : 2 ≤ s)
    (v : Fin (2 ^ (s - 1)) → 𝔽₂ s) (hv_nonzero : ∀ i, v i ≠ 0)
    (u : 𝔽₂ s) (hu : u ≠ 0) (m : Fin s)
    (hm : height hs v hv_nonzero u hu < m) :
    adaptedDual hs v hv_nonzero m u = 0 := by
  classical
  by_contra hne
  have hle := Finset.le_max'
    (Finset.univ.filter fun j : Fin s => adaptedDual hs v hv_nonzero j u ≠ 0)
    m (Finset.mem_filter.mpr ⟨Finset.mem_univ m, hne⟩)
  exact absurd hm (not_lt.mpr hle)

/-- Equation `eq:sameheight`: if $h(u) = h(w)$ then $e_m^*(u + w) = 0$ for all $m \ge h(u)$. -/
lemma adaptedDual_same_height {s : ℕ} (hs : 2 ≤ s)
    (v : Fin (2 ^ (s - 1)) → 𝔽₂ s) (hv_nonzero : ∀ i, v i ≠ 0)
    {u w : 𝔽₂ s} (hu : u ≠ 0) (hw : w ≠ 0)
    (hh : height hs v hv_nonzero u hu = height hs v hv_nonzero w hw)
    (m : Fin s) (hm : height hs v hv_nonzero u hu ≤ m) :
    adaptedDual hs v hv_nonzero m (u + w) = 0 := by
  rw [map_add]
  rcases eq_or_lt_of_le hm with rfl | hlt
  · rw [adaptedDual_height hs v hv_nonzero u hu, hh,
      adaptedDual_height hs v hv_nonzero w hw]
    rfl
  · rw [adaptedDual_vanish_gt hs v hv_nonzero u hu m hlt,
      adaptedDual_vanish_gt hs v hv_nonzero w hw m (hh ▸ hlt), add_zero]

lemma height_eq_iff_mem_layer {s : ℕ} (hs : 2 ≤ s)
    (v : Fin (2 ^ (s - 1)) → 𝔽₂ s) (hv_nonzero : ∀ i, v i ≠ 0)
    (u : 𝔽₂ s) (hu : u ≠ 0) (j : Fin s) :
    height hs v hv_nonzero u hu = j ↔
      u ∈ evenFlag hs v hv_nonzero j.succ ∧ u ∉ evenFlag hs v hv_nonzero j.castSucc := by
  classical
  rw [mem_evenFlag_iff_dual, mem_evenFlag_iff_dual]
  simp only [Fin.val_succ, Fin.val_castSucc, not_forall]
  constructor
  · rintro rfl
    refine ⟨fun m hm => adaptedDual_vanish_gt hs v hv_nonzero u hu m hm, ?_⟩
    refine ⟨height hs v hv_nonzero u hu, le_rfl, ?_⟩
    rw [adaptedDual_height]
    decide
  · rintro ⟨hgt, m₀, hm₀_ge, hm₀_ne⟩
    apply le_antisymm
    · by_contra hnot
      have hlt : j < height hs v hv_nonzero u hu := not_le.mp hnot
      have h0 := hgt (height hs v hv_nonzero u hu) hlt
      rw [adaptedDual_height] at h0
      exact one_ne_zero h0
    · exact le_trans (Fin.le_def.mpr hm₀_ge) (Finset.le_max' _ m₀
        (Finset.mem_filter.mpr ⟨Finset.mem_univ m₀, hm₀_ne⟩))

/-- Every layer of the even flag contains an even number of $v_i$'s. -/
lemma even_height_count {s : ℕ} (hs : 2 ≤ s)
    (v : Fin (2 ^ (s - 1)) → 𝔽₂ s) (hv_nonzero : ∀ i, v i ≠ 0) (j : Fin s) :
    open Classical in
    Even (Finset.univ.filter fun i =>
      height hs v hv_nonzero (v i) (hv_nonzero i) = j).card := by
  classical
  have hpart : (Finset.univ.filter fun i => v i ∈ evenFlag hs v hv_nonzero j.succ) =
      (Finset.univ.filter fun i => v i ∈ evenFlag hs v hv_nonzero j.castSucc) ∪
        (Finset.univ.filter fun i =>
          height hs v hv_nonzero (v i) (hv_nonzero i) = j) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
    rw [height_eq_iff_mem_layer]
    constructor
    · intro hi
      by_cases hic : v i ∈ evenFlag hs v hv_nonzero j.castSucc
      · left; exact hic
      · right; exact ⟨hi, hic⟩
    · rintro (hi | ⟨hi, _⟩)
      · exact evenFlag_step_le hs v hv_nonzero j hi
      · exact hi
  have hdisj : Disjoint
      (Finset.univ.filter fun i => v i ∈ evenFlag hs v hv_nonzero j.castSucc)
      (Finset.univ.filter fun i =>
        height hs v hv_nonzero (v i) (hv_nonzero i) = j) := by
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    simp only [Finset.mem_filter] at hi₁ hi₂
    rw [height_eq_iff_mem_layer] at hi₂
    exact hi₂.2.2 hi₁.2
  have hcard := congrArg Finset.card hpart
  rw [Finset.card_union_of_disjoint hdisj] at hcard
  have he1 := evenFlag_even hs v hv_nonzero j.succ
  have he2 := evenFlag_even hs v hv_nonzero j.castSucc
  rcases he1 with ⟨a, ha⟩
  rcases he2 with ⟨b, hb⟩
  refine ⟨a - b, ?_⟩
  omega

/-- Equation `eq:balance`: $\sum_i e_{h(v_i)}^* = 0$. -/
lemma adaptedDual_sum_eq_zero {s : ℕ} (hs : 2 ≤ s)
    (v : Fin (2 ^ (s - 1)) → 𝔽₂ s) (hv_nonzero : ∀ i, v i ≠ 0) :
    ∑ i : Fin (2 ^ (s - 1)),
      adaptedDual hs v hv_nonzero (height hs v hv_nonzero (v i) (hv_nonzero i)) = 0 := by
  classical
  let h : Fin (2 ^ (s - 1)) → Fin s :=
    fun i => height hs v hv_nonzero (v i) (hv_nonzero i)
  rw [← Finset.sum_fiberwise Finset.univ h]
  apply Finset.sum_eq_zero
  intro j _
  have hcongr : (∑ i ∈ Finset.univ.filter (fun i => h i = j),
      adaptedDual hs v hv_nonzero (height hs v hv_nonzero (v i) (hv_nonzero i))) =
      ∑ _i ∈ Finset.univ.filter (fun i => h i = j), adaptedDual hs v hv_nonzero j := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hij : h i = j := (Finset.mem_filter.mp hi).2
    rw [show height hs v hv_nonzero (v i) (hv_nonzero i) = h i from rfl, hij]
  rw [hcongr, Finset.sum_const]
  rcases even_height_count hs v hv_nonzero j with ⟨k, hk⟩
  have hcard : (Finset.univ.filter fun i => h i = j).card = 2 * k := by
    dsimp only [h]
    rw [hk]
    ring
  rw [hcard, mul_comm 2 k, mul_nsmul]
  have h2 : ∀ f : 𝔽₂ s →ₗ[ZMod 2] ZMod 2, 2 • f = 0 := by
    intro f
    rw [two_smul]
    apply LinearMap.ext
    intro x
    simp only [LinearMap.add_apply, LinearMap.zero_apply]
    generalize f x = y
    fin_cases y <;> rfl
  simp [h2]

end EvenFlag


end Part2

namespace Part3


section Trees

variable {α : Type*} [DecidableEq α]

/-- An unordered binary tree on a finite set `A` (whose size is a power of two),
represented by its `Finset (Finset α)` of nodes. -/
inductive IsTree : Finset α → Finset (Finset α) → Prop where
  | leaf (a : α) : IsTree {a} {{a}}
  | node (A A' A'' : Finset α) (T' T'' : Finset (Finset α)) :
      2 ≤ A.card →
      Disjoint A' A'' →
      A' ∪ A'' = A →
      A'.card = A''.card →
      IsTree A' T' →
      IsTree A'' T'' →
      IsTree A (insert A (T' ∪ T''))

lemma isTree_root_mem {A : Finset α} {T : Finset (Finset α)} (hT : IsTree A T) : A ∈ T := by
  cases hT with
  | leaf a => simp
  | node => exact Finset.mem_insert_self _ _

lemma isTree_subset {A : Finset α} {T : Finset (Finset α)} (hT : IsTree A T) :
    ∀ C ∈ T, C ⊆ A := by
  induction hT with
  | leaf a =>
    intro C hC
    simp only [Finset.mem_singleton] at hC
    subst hC
    exact Finset.Subset.rfl
  | node A A' A'' T' T'' _ _ hU _ _ _ ih' ih'' =>
    intro C hC
    simp only [Finset.mem_insert, Finset.mem_union] at hC
    rcases hC with rfl | hC | hC
    · exact Finset.Subset.rfl
    · exact (ih' C hC).trans (hU ▸ Finset.subset_union_left)
    · exact (ih'' C hC).trans (hU ▸ Finset.subset_union_right)

lemma isTree_nonempty {A : Finset α} {T : Finset (Finset α)} (hT : IsTree A T) :
    ∀ C ∈ T, C.Nonempty := by
  induction hT with
  | leaf a =>
    intro C hC
    simp only [Finset.mem_singleton] at hC
    subst hC
    exact Finset.singleton_nonempty a
  | node A A' A'' T' T'' hA _ hU _ hT' _ ih' ih'' =>
    intro C hC
    simp only [Finset.mem_insert, Finset.mem_union] at hC
    rcases hC with rfl | hC | hC
    · exact Finset.card_pos.mp (by omega)
    · exact ih' C hC
    · exact ih'' C hC

lemma isTree_card_pow_two {A : Finset α} {T : Finset (Finset α)} (hT : IsTree A T) :
    ∃ d : ℕ, A.card = 2 ^ d := by
  induction hT with
  | leaf a => exact ⟨0, by simp⟩
  | node A A' A'' T' T'' _ hDisj hU hEq _ _ ih' _ =>
    rcases ih' with ⟨d, hd⟩
    refine ⟨d + 1, ?_⟩
    have hcard := Finset.card_union_of_disjoint hDisj
    rw [hU] at hcard
    omega

lemma isTree_node_card_pow_two {A : Finset α} {T : Finset (Finset α)} (hT : IsTree A T) :
    ∀ C ∈ T, ∃ r : ℕ, C.card = 2 ^ r := by
  induction hT with
  | leaf a =>
    intro C hC
    simp only [Finset.mem_singleton] at hC
    subst hC
    exact ⟨0, by simp⟩
  | node A A' A'' T' T'' hA hDisj hU hEq hT' hT'' ih' ih'' =>
    intro C hC
    simp only [Finset.mem_insert, Finset.mem_union] at hC
    rcases hC with rfl | hC | hC
    · exact isTree_card_pow_two (IsTree.node _ A' A'' T' T'' hA hDisj hU hEq hT' hT'')
    · exact ih' C hC
    · exact ih'' C hC

lemma isTree_children_eq {A A' A'' : Finset α} {T' T'' : Finset (Finset α)}
    (hA : 2 ≤ A.card) (hDisj : Disjoint A' A'') (hU : A' ∪ A'' = A) (hEq : A'.card = A''.card)
    (hT' : IsTree A' T') (hT'' : IsTree A'' T'') :
    (insert A (T' ∪ T'')).filter (fun C => C.card = A.card / 2) = {A', A''} := by
  have hcard : A.card = A'.card + A''.card := by
    rw [← hU, Finset.card_union_of_disjoint hDisj]
  have hhalf : A.card / 2 = A'.card := by omega
  ext C
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
  constructor
  · rintro ⟨rfl | hC | hC, hCcard⟩
    · omega
    · left
      exact Finset.eq_of_subset_of_card_le (isTree_subset hT' C hC) (by omega)
    · right
      exact Finset.eq_of_subset_of_card_le (isTree_subset hT'' C hC) (by omega)
  · rintro (rfl | rfl)
    · exact ⟨Or.inr (Or.inl (isTree_root_mem hT')), hhalf.symm⟩
    · exact ⟨Or.inr (Or.inr (isTree_root_mem hT'')), by omega⟩

lemma isTree_subtree_filter {A A' A'' : Finset α} {T' T'' : Finset (Finset α)}
    (hA : 2 ≤ A.card) (hDisj : Disjoint A' A'') (hU : A' ∪ A'' = A) (hEq : A'.card = A''.card)
    (hT' : IsTree A' T') (hT'' : IsTree A'' T'') :
    (insert A (T' ∪ T'')).filter (fun C => C ⊆ A') = T' ∧
    (insert A (T' ∪ T'')).filter (fun C => C ⊆ A'') = T'' := by
  have hcard : A.card = A'.card + A''.card := by
    rw [← hU, Finset.card_union_of_disjoint hDisj]
  have hA'_pos : 0 < A'.card := by omega
  have hA''_pos : 0 < A''.card := by omega
  constructor
  · ext C
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_union]
    constructor
    · rintro ⟨rfl | hC | hC, hSub⟩
      · have := Finset.card_le_card hSub; omega
      · exact hC
      · exfalso
        have hCne := isTree_nonempty hT'' C hC
        have hCsub := (isTree_subset hT'' C hC)
        obtain ⟨x, hx⟩ := hCne
        exact Finset.disjoint_left.mp hDisj (hSub hx) (hCsub hx)
    · intro hC
      exact ⟨Or.inr (Or.inl hC), isTree_subset hT' C hC⟩
  · ext C
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_union]
    constructor
    · rintro ⟨rfl | hC | hC, hSub⟩
      · have := Finset.card_le_card hSub; omega
      · exfalso
        have hCne := isTree_nonempty hT' C hC
        have hCsub := (isTree_subset hT' C hC)
        obtain ⟨x, hx⟩ := hCne
        exact Finset.disjoint_left.mp hDisj (hCsub hx) (hSub hx)
      · exact hC
    · intro hC
      exact ⟨Or.inr (Or.inr hC), isTree_subset hT'' C hC⟩

/-- **Chain property**: for every `i ∈ A` and `r` with `2 ^ r ≤ A.card`,
there is a unique node `C ∈ T` of size `2 ^ r` containing `i`. -/
theorem isTree_chain_property {A : Finset α} {T : Finset (Finset α)} (hT : IsTree A T)
    {i : α} (hi : i ∈ A) {r : ℕ} (hr : 2 ^ r ≤ A.card) :
    ∃! C, C ∈ T ∧ i ∈ C ∧ C.card = 2 ^ r := by
  induction hT with
  | leaf a =>
    simp only [Finset.mem_singleton] at hi
    subst hi
    have hr0 : r = 0 := by
      rcases Nat.eq_zero_or_pos r with rfl | hrpos
      · rfl
      · have : 2 ≤ 2 ^ r := Nat.le_self_pow hrpos.ne' 2
        simp at hr
        omega
    subst hr0
    refine ⟨{i}, ⟨by simp, by simp, by simp⟩, ?_⟩
    rintro C ⟨hC, -⟩
    simp only [Finset.mem_singleton] at hC
    exact hC
  | node A A' A'' T' T'' hA hDisj hU hEq hT' hT'' ih' ih'' =>
    have hcard : A.card = A'.card + A''.card := by
      rw [← hU, Finset.card_union_of_disjoint hDisj]
    rcases eq_or_lt_of_le hr with hEqCard | hLtCard
    · refine ⟨A, ⟨Finset.mem_insert_self _ _, hi, hEqCard.symm⟩, ?_⟩
      rintro C ⟨hC, _, hCcard⟩
      simp only [Finset.mem_insert, Finset.mem_union] at hC
      rcases hC with rfl | hC | hC
      · rfl
      · have := Finset.card_le_card (isTree_subset hT' C hC); omega
      · have := Finset.card_le_card (isTree_subset hT'' C hC); omega
    · have hr' : 2 ^ r ≤ A'.card := by
        obtain ⟨d, hd⟩ := isTree_card_pow_two hT'
        rw [hd] at hcard hEq ⊢
        have hA2 : A.card = 2 ^ (d + 1) := by rw [pow_succ']; omega
        rw [hA2] at hLtCard
        have : r < d + 1 := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hLtCard
        exact Nat.pow_le_pow_right (by omega) (by omega)
      rw [← hU, Finset.mem_union] at hi
      rcases hi with hi' | hi''
      · obtain ⟨C, ⟨hCT', hiC, hCcard⟩, huniq⟩ := ih' hi' hr'
        refine ⟨C,
          ⟨Finset.mem_insert_of_mem (Finset.mem_union_left _ hCT'), hiC, hCcard⟩, ?_⟩
        rintro D ⟨hDT, hiD, hDcard⟩
        simp only [Finset.mem_insert, Finset.mem_union] at hDT
        rcases hDT with rfl | hD' | hD''
        · omega
        · exact huniq D ⟨hD', hiD, hDcard⟩
        · exfalso
          exact Finset.disjoint_left.mp hDisj hi' (isTree_subset hT'' D hD'' hiD)
      · have hr'' : 2 ^ r ≤ A''.card := hEq ▸ hr'
        obtain ⟨C, ⟨hCT'', hiC, hCcard⟩, huniq⟩ := ih'' hi'' hr''
        refine ⟨C,
          ⟨Finset.mem_insert_of_mem (Finset.mem_union_right _ hCT''), hiC, hCcard⟩, ?_⟩
        rintro D ⟨hDT, hiD, hDcard⟩
        simp only [Finset.mem_insert, Finset.mem_union] at hDT
        rcases hDT with rfl | hD' | hD''
        · omega
        · exfalso
          exact Finset.disjoint_left.mp hDisj (isTree_subset hT' D hD' hiD) hi''
        · exact huniq D ⟨hD'', hiD, hDcard⟩

/-- Every node `C ∈ T` of size at least 2 is itself the root of a subtree `{D ∈ T | D ⊆ C}`
and has a unique pair of children `{C', C''} ⊆ T` of size `C.card / 2`. -/
lemma isTree_subtree {A : Finset α} {T : Finset (Finset α)} (hT : IsTree A T) :
    ∀ C ∈ T, IsTree C (T.filter (fun D => D ⊆ C)) := by
  induction hT with
  | leaf a =>
    intro C hC
    simp only [Finset.mem_singleton] at hC
    subst hC
    have hf : ({{a}} : Finset (Finset α)).filter (fun D => D ⊆ {a}) = {{a}} := by
      ext D; simp; tauto
    rw [hf]
    exact IsTree.leaf a
  | node A A' A'' T' T'' hA hDisj hU hEq hT' hT'' ih' ih'' =>
    intro C hC
    simp only [Finset.mem_insert, Finset.mem_union] at hC
    rcases hC with rfl | hC | hC
    · have hf : (insert C (T' ∪ T'')).filter (fun D => D ⊆ C) = insert C (T' ∪ T'') := by
        refine Finset.filter_true_of_mem ?_
        exact isTree_subset (IsTree.node C A' A'' T' T'' hA hDisj hU hEq hT' hT'')
      rw [hf]
      exact IsTree.node C A' A'' T' T'' hA hDisj hU hEq hT' hT''
    · have hsub : C ⊆ A' := isTree_subset hT' C hC
      have h1 := (isTree_subtree_filter hA hDisj hU hEq hT' hT'').1
      have hf : (insert A (T' ∪ T'')).filter (fun D => D ⊆ C) =
          T'.filter (fun D => D ⊆ C) := by
        ext D
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hD, hDC⟩
          have hDA' : D ⊆ A' := hDC.trans hsub
          have hDT' : D ∈ T' := by
            rw [← h1]
            exact Finset.mem_filter.mpr ⟨hD, hDA'⟩
          exact ⟨hDT', hDC⟩
        · rintro ⟨hDT', hDC⟩
          exact ⟨Finset.mem_insert_of_mem (Finset.mem_union_left _ hDT'), hDC⟩
      rw [hf]
      exact ih' C hC
    · have hsub : C ⊆ A'' := isTree_subset hT'' C hC
      have h2 := (isTree_subtree_filter hA hDisj hU hEq hT' hT'').2
      have hf : (insert A (T' ∪ T'')).filter (fun D => D ⊆ C) =
          T''.filter (fun D => D ⊆ C) := by
        ext D
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hD, hDC⟩
          have hDA'' : D ⊆ A'' := hDC.trans hsub
          have hDT'' : D ∈ T'' := by
            rw [← h2]
            exact Finset.mem_filter.mpr ⟨hD, hDA''⟩
          exact ⟨hDT'', hDC⟩
        · rintro ⟨hDT'', hDC⟩
          exact ⟨Finset.mem_insert_of_mem (Finset.mem_union_right _ hDT''), hDC⟩
      rw [hf]
      exact ih'' C hC

/-- Unique children property for any node `C ∈ T` with `2 ≤ C.card`. -/
theorem isTree_unique_children {A : Finset α} {T : Finset (Finset α)} (hT : IsTree A T)
    {C : Finset α} (hC : C ∈ T) (hC2 : 2 ≤ C.card) :
    ∃ C' C'' : Finset α,
      Disjoint C' C'' ∧ C' ∪ C'' = C ∧ C'.card = C''.card ∧
      T.filter (fun D => D ∈ T ∧ D.card = C.card / 2 ∧ D ⊆ C) = {C', C''} := by
  have hSub := isTree_subtree hT C hC
  generalize hF : T.filter (fun D => D ⊆ C) = F at hSub
  cases hSub with
  | leaf a => simp at hC2
  | node _ C' C'' T' T'' hC2' hDisj hU hEq hT' hT'' =>
    refine ⟨C', C'', hDisj, hU, hEq, ?_⟩
    have hch := isTree_children_eq hC2' hDisj hU hEq hT' hT''
    have hcardC : C.card = C'.card + C''.card := by
      rw [← hU, Finset.card_union_of_disjoint hDisj]
    ext D
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hDT, -, hDcard, hDC⟩
      have hDmem : D ∈ insert C (T' ∪ T'') := by
        rw [← hF]
        exact Finset.mem_filter.mpr ⟨hDT, hDC⟩
      have hDfilt : D ∈ (insert C (T' ∪ T'')).filter (fun E => E.card = C.card / 2) :=
        Finset.mem_filter.mpr ⟨hDmem, hDcard⟩
      rw [hch] at hDfilt
      simpa using hDfilt
    · intro hD
      simp only [Finset.mem_insert, Finset.mem_singleton] at hD
      rcases hD with rfl | rfl
      · have hmem : D ∈ insert C (T' ∪ T'') :=
          Finset.mem_insert_of_mem (Finset.mem_union_left _ (isTree_root_mem hT'))
        rw [← hF] at hmem
        have ⟨hDT, hDC⟩ := Finset.mem_filter.mp hmem
        exact ⟨hDT, hDT, by omega, hDC⟩
      · have hmem : D ∈ insert C (T' ∪ T'') :=
          Finset.mem_insert_of_mem (Finset.mem_union_right _ (isTree_root_mem hT''))
        rw [← hF] at hmem
        have ⟨hDT, hDC⟩ := Finset.mem_filter.mp hmem
        exact ⟨hDT, hDT, by omega, hDC⟩

/-- The tree induced by an ordering `w` of a set of size `2 ^ d`. -/
def inducedTree : List α → Finset (Finset α)
  | [] => ∅
  | [a] => {{a}}
  | a :: b :: t =>
    let w := a :: b :: t
    let half := w.length / 2
    insert w.toFinset (inducedTree (w.take half) ∪ inducedTree (w.drop half))
termination_by w => w.length
decreasing_by
  all_goals
    simp only [List.length_take, List.length_drop, List.length_cons]
    omega

lemma inducedTree_singleton (a : α) : inducedTree [a] = {{a}} := by
  simp [inducedTree]

lemma inducedTree_split {w : List α} (hw : 2 ≤ w.length) :
    inducedTree w =
      insert w.toFinset
        (inducedTree (w.take (w.length / 2)) ∪ inducedTree (w.drop (w.length / 2))) := by
  match w with
  | [] => simp at hw
  | [_] => simp at hw
  | a :: b :: t =>
    simp [inducedTree]

/-- The `Finset` of all orderings (`Nodup` lists with `toFinset = A`) of `A`. -/
noncomputable def orderings (A : Finset α) : Finset (List α) :=
  A.toList.permutations.toFinset

lemma mem_orderings_iff {A : Finset α} {w : List α} :
    w ∈ orderings A ↔ w.Nodup ∧ w.toFinset = A := by
  simp only [orderings, List.mem_toFinset, List.mem_permutations]
  constructor
  · intro h
    refine ⟨h.nodup_iff.mpr A.nodup_toList, ?_⟩
    ext x
    simp [h.mem_iff]
  · rintro ⟨hnodup, hfin⟩
    refine (List.perm_ext_iff_of_nodup hnodup A.nodup_toList).mpr ?_
    intro x
    rw [← List.mem_toFinset, hfin, Finset.mem_toList]

lemma inducedTree_isTree_of_pow_two {w : List α} {d : ℕ}
    (hw_nodup : w.Nodup) (hw_len : w.length = 2 ^ d) :
    IsTree w.toFinset (inducedTree w) := by
  induction d generalizing w with
  | zero =>
    rw [pow_zero] at hw_len
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hw_len
    simp [inducedTree_singleton, IsTree.leaf]
  | succ d ih =>
    have hw2 : 2 ≤ w.length := by
      rw [hw_len, pow_succ]
      exact Nat.le_mul_of_pos_left 2 (Nat.pos_of_ne_zero (by positivity))
    rw [inducedTree_split hw2]
    set half := w.length / 2
    have hhalf : half = 2 ^ d := by
      rw [show half = w.length / 2 from rfl, hw_len, pow_succ, Nat.mul_div_left _ (by omega)]
    set w₁ := w.take half
    set w₂ := w.drop half
    have hw_app : w₁ ++ w₂ = w := List.take_append_drop half w
    have hnodup12 : (w₁ ++ w₂).Nodup := hw_app ▸ hw_nodup
    have hnodup1 : w₁.Nodup := hnodup12.of_append_left
    have hnodup2 : w₂.Nodup := hnodup12.of_append_right
    have hdisj_list : List.Disjoint w₁ w₂ := List.disjoint_of_nodup_append hnodup12
    have hdisj : Disjoint w₁.toFinset w₂.toFinset := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact hdisj_list (List.mem_toFinset.mp hx1) (List.mem_toFinset.mp hx2)
    have hU : w₁.toFinset ∪ w₂.toFinset = w.toFinset := by
      rw [← List.toFinset_append, hw_app]
    have hlen1 : w₁.length = 2 ^ d := by
      rw [List.length_take, hhalf, hw_len]
      exact min_eq_left (Nat.pow_le_pow_right (by omega) (by omega))
    have hlen2 : w₂.length = 2 ^ d := by
      rw [List.length_drop, hw_len, hhalf, pow_succ]
      omega
    have hcard_eq : w₁.toFinset.card = w₂.toFinset.card := by
      rw [List.toFinset_card_of_nodup hnodup1, List.toFinset_card_of_nodup hnodup2, hlen1, hlen2]
    have hcardA : 2 ≤ w.toFinset.card := by
      rw [List.toFinset_card_of_nodup hw_nodup]
      exact hw2
    exact IsTree.node w.toFinset w₁.toFinset w₂.toFinset (inducedTree w₁) (inducedTree w₂)
      hcardA hdisj hU hcard_eq (ih hnodup1 hlen1) (ih hnodup2 hlen2)

/-- The `Finset` of orderings of `A` that induce `T`. -/
noncomputable def treeOrderings (A : Finset α) (T : Finset (Finset α)) : Finset (List α) :=
  (orderings A).filter (fun w => inducedTree w = T)

lemma mem_treeOrderings_iff {A : Finset α} {T : Finset (Finset α)} {w : List α} :
    w ∈ treeOrderings A T ↔ w.Nodup ∧ w.toFinset = A ∧ inducedTree w = T := by
  simp [treeOrderings, mem_orderings_iff, and_assoc]

lemma treeOrderings_node_eq {A A' A'' : Finset α} {T' T'' : Finset (Finset α)}
    (hA : 2 ≤ A.card) (hDisj : Disjoint A' A'') (hU : A' ∪ A'' = A) (hEq : A'.card = A''.card)
    (hT' : IsTree A' T') (hT'' : IsTree A'' T'') :
    treeOrderings A (insert A (T' ∪ T'')) =
      (treeOrderings A' T' ×ˢ treeOrderings A'' T'').image (fun p => p.1 ++ p.2) ∪
      (treeOrderings A'' T'' ×ˢ treeOrderings A' T').image (fun p => p.1 ++ p.2) := by
  have hcard : A.card = A'.card + A''.card := by
    rw [← hU, Finset.card_union_of_disjoint hDisj]
  have hhalf : A.card / 2 = A'.card := by omega
  have hch := isTree_children_eq hA hDisj hU hEq hT' hT''
  have hsub := isTree_subtree_filter hA hDisj hU hEq hT' hT''
  ext w
  simp only [mem_treeOrderings_iff, Finset.mem_union, Finset.mem_image, Finset.mem_product]
  constructor
  · rintro ⟨hw_nodup, hw_fin, hw_tree⟩
    have hw_len : w.length = A.card := by
      rw [← hw_fin, List.toFinset_card_of_nodup hw_nodup]
    have hw2 : 2 ≤ w.length := hw_len ▸ hA
    set w₁ := w.take (w.length / 2)
    set w₂ := w.drop (w.length / 2)
    have hw_app : w₁ ++ w₂ = w := List.take_append_drop _ w
    have hnodup12 : (w₁ ++ w₂).Nodup := hw_app ▸ hw_nodup
    have hnodup1 : w₁.Nodup := hnodup12.of_append_left
    have hnodup2 : w₂.Nodup := hnodup12.of_append_right
    have hlen1 : w₁.length = A'.card := by
      rw [List.length_take, hw_len, hhalf]
      exact min_eq_left (by omega)
    have hlen2 : w₂.length = A''.card := by
      rw [List.length_drop, hw_len]
      omega
    obtain ⟨d', hd'⟩ := isTree_card_pow_two hT'
    have hT1 : IsTree w₁.toFinset (inducedTree w₁) :=
      inducedTree_isTree_of_pow_two hnodup1 (hlen1.trans hd')
    have hT2 : IsTree w₂.toFinset (inducedTree w₂) :=
      inducedTree_isTree_of_pow_two hnodup2 (hlen2.trans (hEq.symm.trans hd'))
    have htree_eq : insert A (inducedTree w₁ ∪ inducedTree w₂) = insert A (T' ∪ T'') := by
      rw [← hw_fin, ← inducedTree_split hw2, hw_fin, hw_tree]
    have hmem1 : w₁.toFinset ∈ insert A (T' ∪ T'') := by
      rw [← htree_eq]
      exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (isTree_root_mem hT1))
    have hmem2 : w₂.toFinset ∈ insert A (T' ∪ T'') := by
      rw [← htree_eq]
      exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (isTree_root_mem hT2))
    have hcard1 : w₁.toFinset.card = A.card / 2 := by
      rw [List.toFinset_card_of_nodup hnodup1, hlen1, hhalf]
    have hcard2 : w₂.toFinset.card = A.card / 2 := by
      rw [List.toFinset_card_of_nodup hnodup2, hlen2]; omega
    have h1_cases : w₁.toFinset = A' ∨ w₁.toFinset = A'' := by
      have hfilt : w₁.toFinset ∈
          (insert A (T' ∪ T'')).filter (fun C => C.card = A.card / 2) :=
        Finset.mem_filter.mpr ⟨hmem1, hcard1⟩
      rw [hch] at hfilt
      simpa using hfilt
    have hdisj12 : Disjoint w₁.toFinset w₂.toFinset := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact List.disjoint_of_nodup_append hnodup12 (List.mem_toFinset.mp hx1)
        (List.mem_toFinset.mp hx2)
    have hU12 : w₁.toFinset ∪ w₂.toFinset = A := by
      rw [← List.toFinset_append, hw_app, hw_fin]
    have hA'_ne : A' ≠ A'' := by
      intro heq
      rw [heq] at hDisj
      have hbot : A'' = ∅ := disjoint_self.mp hDisj
      rw [hbot] at hEq
      simp only [Finset.card_empty] at hEq
      omega
    rcases h1_cases with hw1_eq | hw1_eq
    · have hw2_eq : w₂.toFinset = A'' := by
        have h2_cases : w₂.toFinset = A' ∨ w₂.toFinset = A'' := by
          have hfilt : w₂.toFinset ∈
              (insert A (T' ∪ T'')).filter (fun C => C.card = A.card / 2) :=
            Finset.mem_filter.mpr ⟨hmem2, hcard2⟩
          rw [hch] at hfilt
          simpa using hfilt
        rcases h2_cases with h2 | h2
        · exfalso
          rw [hw1_eq, h2] at hdisj12
          have hbot : A' = ∅ := disjoint_self.mp hdisj12
          rw [hbot] at hEq
          simp only [Finset.card_empty] at hEq
          omega
        · exact h2
      have htree1 : inducedTree w₁ = T' := by
        rw [← hsub.1]
        ext C
        simp only [Finset.mem_filter]
        constructor
        · intro hC
          have hCA' : C ⊆ A' := hw1_eq ▸ isTree_subset hT1 C hC
          have hCmem : C ∈ insert A (T' ∪ T'') := by
            rw [← htree_eq]
            exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hC)
          exact ⟨hCmem, hCA'⟩
        · rintro ⟨hCmem, hCA'⟩
          rw [← htree_eq] at hCmem
          simp only [Finset.mem_insert, Finset.mem_union] at hCmem
          rcases hCmem with rfl | hC1 | hC2
          · have := Finset.card_le_card hCA'; omega
          · exact hC1
          · exfalso
            obtain ⟨x, hx⟩ := isTree_nonempty hT2 C hC2
            have hx2 := isTree_subset hT2 C hC2 hx
            rw [hw2_eq] at hx2
            exact Finset.disjoint_left.mp hDisj (hCA' hx) hx2
      have htree2 : inducedTree w₂ = T'' := by
        rw [← hsub.2]
        ext C
        simp only [Finset.mem_filter]
        constructor
        · intro hC
          have hCA'' : C ⊆ A'' := hw2_eq ▸ isTree_subset hT2 C hC
          have hCmem : C ∈ insert A (T' ∪ T'') := by
            rw [← htree_eq]
            exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hC)
          exact ⟨hCmem, hCA''⟩
        · rintro ⟨hCmem, hCA''⟩
          rw [← htree_eq] at hCmem
          simp only [Finset.mem_insert, Finset.mem_union] at hCmem
          rcases hCmem with rfl | hC1 | hC2
          · have := Finset.card_le_card hCA''; omega
          · exfalso
            obtain ⟨x, hx⟩ := isTree_nonempty hT1 C hC1
            have hx1 := isTree_subset hT1 C hC1 hx
            rw [hw1_eq] at hx1
            exact Finset.disjoint_left.mp hDisj hx1 (hCA'' hx)
          · exact hC2
      left
      exact ⟨(w₁, w₂),
        ⟨⟨hnodup1, hw1_eq, htree1⟩, ⟨hnodup2, hw2_eq, htree2⟩⟩, hw_app⟩
    · have hw2_eq : w₂.toFinset = A' := by
        have h2_cases : w₂.toFinset = A' ∨ w₂.toFinset = A'' := by
          have hfilt : w₂.toFinset ∈
              (insert A (T' ∪ T'')).filter (fun C => C.card = A.card / 2) :=
            Finset.mem_filter.mpr ⟨hmem2, hcard2⟩
          rw [hch] at hfilt
          simpa using hfilt
        rcases h2_cases with h2 | h2
        · exact h2
        · exfalso
          rw [hw1_eq, h2] at hdisj12
          have hbot : A'' = ∅ := disjoint_self.mp hdisj12
          rw [hbot] at hEq
          simp only [Finset.card_empty] at hEq
          omega
      have htree1 : inducedTree w₁ = T'' := by
        rw [← hsub.2]
        ext C
        simp only [Finset.mem_filter]
        constructor
        · intro hC
          have hCA'' : C ⊆ A'' := hw1_eq ▸ isTree_subset hT1 C hC
          have hCmem : C ∈ insert A (T' ∪ T'') := by
            rw [← htree_eq]
            exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hC)
          exact ⟨hCmem, hCA''⟩
        · rintro ⟨hCmem, hCA''⟩
          rw [← htree_eq] at hCmem
          simp only [Finset.mem_insert, Finset.mem_union] at hCmem
          rcases hCmem with rfl | hC1 | hC2
          · have := Finset.card_le_card hCA''; omega
          · exact hC1
          · exfalso
            obtain ⟨x, hx⟩ := isTree_nonempty hT2 C hC2
            have hx2 := isTree_subset hT2 C hC2 hx
            rw [hw2_eq] at hx2
            exact Finset.disjoint_left.mp hDisj hx2 (hCA'' hx)
      have htree2 : inducedTree w₂ = T' := by
        rw [← hsub.1]
        ext C
        simp only [Finset.mem_filter]
        constructor
        · intro hC
          have hCA' : C ⊆ A' := hw2_eq ▸ isTree_subset hT2 C hC
          have hCmem : C ∈ insert A (T' ∪ T'') := by
            rw [← htree_eq]
            exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hC)
          exact ⟨hCmem, hCA'⟩
        · rintro ⟨hCmem, hCA'⟩
          rw [← htree_eq] at hCmem
          simp only [Finset.mem_insert, Finset.mem_union] at hCmem
          rcases hCmem with rfl | hC1 | hC2
          · have := Finset.card_le_card hCA'; omega
          · exfalso
            obtain ⟨x, hx⟩ := isTree_nonempty hT1 C hC1
            have hx1 := isTree_subset hT1 C hC1 hx
            rw [hw1_eq] at hx1
            exact Finset.disjoint_left.mp hDisj (hCA' hx) hx1
          · exact hC2
      right
      exact ⟨(w₁, w₂),
        ⟨⟨hnodup1, hw1_eq, htree1⟩, ⟨hnodup2, hw2_eq, htree2⟩⟩, hw_app⟩
  · rintro (⟨⟨w₁, w₂⟩, ⟨⟨hn1, hf1, ht1⟩, ⟨hn2, hf2, ht2⟩⟩, rfl⟩ |
            ⟨⟨w₁, w₂⟩, ⟨⟨hn1, hf1, ht1⟩, ⟨hn2, hf2, ht2⟩⟩, rfl⟩)
    · have hlen1 : w₁.length = A'.card := by rw [← hf1, List.toFinset_card_of_nodup hn1]
      have hlen2 : w₂.length = A''.card := by rw [← hf2, List.toFinset_card_of_nodup hn2]
      have hw_nodup : (w₁ ++ w₂).Nodup := by
        refine List.nodup_append.mpr ⟨hn1, hn2, ?_⟩
        intro x hx1 y hx2 heq
        subst heq
        rw [← List.mem_toFinset, hf1] at hx1
        rw [← List.mem_toFinset, hf2] at hx2
        exact Finset.disjoint_left.mp hDisj hx1 hx2
      have hw_fin : (w₁ ++ w₂).toFinset = A := by
        rw [List.toFinset_append, hf1, hf2, hU]
      have hw_len : (w₁ ++ w₂).length = A.card := by
        rw [List.length_append, hlen1, hlen2, hcard]
      have hw2 : 2 ≤ (w₁ ++ w₂).length := hw_len ▸ hA
      have hhalf_eq : (w₁ ++ w₂).length / 2 = w₁.length := by rw [hw_len, hlen1, hhalf]
      refine ⟨hw_nodup, hw_fin, ?_⟩
      rw [inducedTree_split hw2, hw_fin, hhalf_eq, List.take_left, List.drop_left, ht1, ht2]
    · have hlen1 : w₁.length = A''.card := by rw [← hf1, List.toFinset_card_of_nodup hn1]
      have hlen2 : w₂.length = A'.card := by rw [← hf2, List.toFinset_card_of_nodup hn2]
      have hw_nodup : (w₁ ++ w₂).Nodup := by
        refine List.nodup_append.mpr ⟨hn1, hn2, ?_⟩
        intro x hx1 y hx2 heq
        subst heq
        rw [← List.mem_toFinset, hf1] at hx1
        rw [← List.mem_toFinset, hf2] at hx2
        exact Finset.disjoint_left.mp hDisj hx2 hx1
      have hw_fin : (w₁ ++ w₂).toFinset = A := by
        rw [List.toFinset_append, hf1, hf2, Finset.union_comm, hU]
      have hw_len : (w₁ ++ w₂).length = A.card := by
        rw [List.length_append, hlen1, hlen2]; omega
      have hw2 : 2 ≤ (w₁ ++ w₂).length := hw_len ▸ hA
      have hhalf_eq : (w₁ ++ w₂).length / 2 = w₁.length := by rw [hw_len, hlen1]; omega
      refine ⟨hw_nodup, hw_fin, ?_⟩
      rw [inducedTree_split hw2, hw_fin, hhalf_eq, List.take_left, List.drop_left,
        ht1, ht2, Finset.union_comm]

lemma treeOrderings_node_disjoint {A A' A'' : Finset α} {T' T'' : Finset (Finset α)}
    (hA : 2 ≤ A.card) (hDisj : Disjoint A' A'') (hU : A' ∪ A'' = A) (hEq : A'.card = A''.card) :
    Disjoint
      ((treeOrderings A' T' ×ˢ treeOrderings A'' T'').image (fun p => p.1 ++ p.2))
      ((treeOrderings A'' T'' ×ˢ treeOrderings A' T').image (fun p => p.1 ++ p.2)) := by
  have hcard : A.card = A'.card + A''.card := by
    rw [← hU, Finset.card_union_of_disjoint hDisj]
  rw [Finset.disjoint_left]
  rintro w hw1 hw2
  simp only [Finset.mem_image, Finset.mem_product, mem_treeOrderings_iff] at hw1 hw2
  obtain ⟨⟨u₁, u₂⟩, ⟨⟨hn1, hf1, _⟩, ⟨hn2, hf2, _⟩⟩, rfl⟩ := hw1
  obtain ⟨⟨v₁, v₂⟩, ⟨⟨hm1, hg1, _⟩, ⟨hm2, hg2, _⟩⟩, happ⟩ := hw2
  dsimp only at happ
  have hlen_u1 : u₁.length = A'.card := by rw [← hf1, List.toFinset_card_of_nodup hn1]
  have hlen_v1 : v₁.length = A''.card := by rw [← hg1, List.toFinset_card_of_nodup hm1]
  have hlen_eq : u₁.length = v₁.length := by rw [hlen_u1, hlen_v1, hEq]
  have hu1v1 : u₁ = v₁ := by
    have htake := congrArg (List.take u₁.length) happ
    rw [List.take_left] at htake
    conv_lhs at htake => rw [hlen_eq, List.take_left]
    exact htake.symm
  rw [hu1v1, hg1] at hf1
  rw [hf1] at hDisj
  have hbot : A' = ∅ := disjoint_self.mp hDisj
  rw [hbot] at hEq
  simp only [Finset.card_empty] at hEq
  omega

lemma treeOrderings_append_injOn {A B : Finset α} {TA TB : Finset (Finset α)} :
    Set.InjOn (fun p : List α × List α => p.1 ++ p.2)
      (treeOrderings A TA ×ˢ treeOrderings B TB : Finset (List α × List α)) := by
  rintro ⟨u₁, u₂⟩ hu ⟨v₁, v₂⟩ hv happ
  dsimp only at happ
  simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, mem_treeOrderings_iff] at hu hv
  have hlen1 : u₁.length = A.card := by rw [← hu.1.2.1, List.toFinset_card_of_nodup hu.1.1]
  have hlen2 : v₁.length = A.card := by rw [← hv.1.2.1, List.toFinset_card_of_nodup hv.1.1]
  have hu1v1 : u₁ = v₁ := by
    have htake := congrArg (List.take u₁.length) happ
    rw [List.take_left] at htake
    conv_rhs at htake => rw [hlen1, ← hlen2, List.take_left]
    exact htake
  subst hu1v1
  have hu2v2 : u₂ = v₂ := (List.append_right_inj u₁).mp happ
  subst hu2v2
  rfl

/-- **Lemma (`lem:count`)**: Every tree on `A` is induced by exactly `2 ^ (A.card - 1)`
orderings of `A`. -/
theorem treeOrderings_card {A : Finset α} {T : Finset (Finset α)} (hT : IsTree A T) :
    (treeOrderings A T).card = 2 ^ (A.card - 1) := by
  induction hT with
  | leaf a =>
    have hEq : treeOrderings {a} {{a}} = {[a]} := by
      ext w
      simp only [mem_treeOrderings_iff, Finset.mem_singleton]
      constructor
      · rintro ⟨hw_nodup, hw_fin, _⟩
        have hlen : w.length = 1 := by
          rw [← List.toFinset_card_of_nodup hw_nodup, hw_fin, Finset.card_singleton]
        obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp hlen
        simpa using hw_fin
      · rintro rfl
        exact ⟨by simp, by simp, inducedTree_singleton a⟩
    rw [hEq, Finset.card_singleton, Finset.card_singleton, Nat.sub_self, pow_zero]
  | node A A' A'' T' T'' hA hDisj hU hEq hT' hT'' ih' ih'' =>
    have hcard : A.card = A'.card + A''.card := by
      rw [← hU, Finset.card_union_of_disjoint hDisj]
    have hA'_pos : 1 ≤ A'.card := by omega
    have hA''_pos : 1 ≤ A''.card := by omega
    rw [treeOrderings_node_eq hA hDisj hU hEq hT' hT'',
      Finset.card_union_of_disjoint (treeOrderings_node_disjoint hA hDisj hU hEq),
      Finset.card_image_of_injOn treeOrderings_append_injOn,
      Finset.card_image_of_injOn treeOrderings_append_injOn,
      Finset.card_product, Finset.card_product, ih', ih'']
    calc
      2 ^ (A'.card - 1) * 2 ^ (A''.card - 1) + 2 ^ (A''.card - 1) * 2 ^ (A'.card - 1)
        = 2 * (2 ^ (A'.card - 1) * 2 ^ (A''.card - 1)) := by ring
      _ = 2 * 2 ^ ((A'.card - 1) + (A''.card - 1)) := by rw [← pow_add]
      _ = 2 ^ ((A'.card - 1) + (A''.card - 1) + 1) := by rw [pow_succ']
      _ = 2 ^ (A.card - 1) := by congr 1; omega

end Trees

section TreeSum

variable {α G K : Type*} [DecidableEq α] [Ring G] [AddCommGroup K]

/-- Abstract signed-translation system capturing the algebraic properties of
`B_i = J_0^{-1} J_i` and their classes `b_i ∈ V × V^*` from Lemma `lem:calculus`. -/
structure SignedTransSystem (α G K : Type*) [Ring G] [AddCommGroup K] where
  b : α → K
  form : K → K → ZMod 2
  form_symm : ∀ x y, form x y = form y x
  B : α → G
  isSignedTrans : K → G → Prop
  isSignedTrans_B : ∀ i, isSignedTrans (b i) (B i)
  isSignedTrans_one : isSignedTrans 0 1
  isSignedTrans_mul : ∀ {κ₁ κ₂ X Y},
    isSignedTrans κ₁ X → isSignedTrans κ₂ Y → isSignedTrans (κ₁ + κ₂) (X * Y)
  comm_law : ∀ {κ₁ κ₂ X Y},
    isSignedTrans κ₁ X → isSignedTrans κ₂ Y →
    Y * X = if form κ₁ κ₂ = 0 then X * Y else -(X * Y)

/-- The class `b_A = ∑ i ∈ A, b_i` of a label set `A`. -/
def classSum (sys : SignedTransSystem α G K) (A : Finset α) : K :=
  ∑ i ∈ A, sys.b i

/-- The product `B_w = B_{i_1} ⋯ B_{i_k}` for a list `w` of labels. -/
def wordProd (sys : SignedTransSystem α G K) (w : List α) : G :=
  (w.map sys.B).prod

omit [DecidableEq α] in
lemma wordProd_nil (sys : SignedTransSystem α G K) : wordProd sys [] = 1 := by
  simp [wordProd]

omit [DecidableEq α] in
lemma wordProd_singleton (sys : SignedTransSystem α G K) (a : α) :
    wordProd sys [a] = sys.B a := by
  simp [wordProd]

omit [DecidableEq α] in
lemma wordProd_append (sys : SignedTransSystem α G K) (w₁ w₂ : List α) :
    wordProd sys (w₁ ++ w₂) = wordProd sys w₁ * wordProd sys w₂ := by
  simp [wordProd]

lemma isSignedTrans_wordProd (sys : SignedTransSystem α G K) {w : List α}
    (hw : w.Nodup) : sys.isSignedTrans (classSum sys w.toFinset) (wordProd sys w) := by
  induction w with
  | nil =>
    simp [classSum, wordProd_nil, sys.isSignedTrans_one]
  | cons a t ih =>
    rw [List.nodup_cons] at hw
    have ha : a ∉ t.toFinset := by simpa using hw.1
    have hsum : classSum sys (a :: t).toFinset = sys.b a + classSum sys t.toFinset := by
      simp [classSum, Finset.sum_insert ha]
    rw [hsum, wordProd, List.map_cons, List.prod_cons]
    exact sys.isSignedTrans_mul (sys.isSignedTrans_B a) (ih hw.2)

/-- A tree `T` on `A` is **good** if every node `C ∈ T` of size `≥ 2` with children
`C', C'' ∈ T` satisfies `form (b_{C'}) (b_{C''}) = 0`. -/
def IsGoodTree (sys : SignedTransSystem α G K) (T : Finset (Finset α)) : Prop :=
  ∀ C ∈ T, 2 ≤ C.card →
    ∀ C' ∈ T, ∀ C'' ∈ T, Disjoint C' C'' → C' ∪ C'' = C → C'.card = C''.card →
      sys.form (classSum sys C') (classSum sys C'') = 0

noncomputable scoped instance (sys : SignedTransSystem α G K) :
    DecidablePred (IsGoodTree sys) :=
  Classical.decPred _

lemma isGoodTree_leaf (sys : SignedTransSystem α G K) (a : α) :
    IsGoodTree sys ({{a}} : Finset (Finset α)) := by
  intro C hC hC2
  simp only [Finset.mem_singleton] at hC
  subst hC
  simp at hC2

lemma isGoodTree_node_iff (sys : SignedTransSystem α G K)
    {A A' A'' : Finset α} {T' T'' : Finset (Finset α)}
    (hA : 2 ≤ A.card) (hDisj : Disjoint A' A'') (hU : A' ∪ A'' = A) (hEq : A'.card = A''.card)
    (hT' : IsTree A' T') (hT'' : IsTree A'' T'') :
    IsGoodTree sys (insert A (T' ∪ T'')) ↔
      sys.form (classSum sys A') (classSum sys A'') = 0 ∧
      IsGoodTree sys T' ∧ IsGoodTree sys T'' := by
  have hch := isTree_children_eq hA hDisj hU hEq hT' hT''
  have hsub := isTree_subtree_filter hA hDisj hU hEq hT' hT''
  have hcard : A.card = A'.card + A''.card := by
    rw [← hU, Finset.card_union_of_disjoint hDisj]
  constructor
  · intro hG
    refine ⟨?_, ?_, ?_⟩
    · exact hG A (Finset.mem_insert_self _ _) hA
        A' (Finset.mem_insert_of_mem (Finset.mem_union_left _ (isTree_root_mem hT')))
        A'' (Finset.mem_insert_of_mem (Finset.mem_union_right _ (isTree_root_mem hT'')))
        hDisj hU hEq
    · intro C hC hC2 C' hC' C'' hC'' hD hUC hEC
      exact hG C (Finset.mem_insert_of_mem (Finset.mem_union_left _ hC)) hC2
        C' (Finset.mem_insert_of_mem (Finset.mem_union_left _ hC'))
        C'' (Finset.mem_insert_of_mem (Finset.mem_union_left _ hC''))
        hD hUC hEC
    · intro C hC hC2 C' hC' C'' hC'' hD hUC hEC
      exact hG C (Finset.mem_insert_of_mem (Finset.mem_union_right _ hC)) hC2
        C' (Finset.mem_insert_of_mem (Finset.mem_union_right _ hC'))
        C'' (Finset.mem_insert_of_mem (Finset.mem_union_right _ hC''))
        hD hUC hEC
  · rintro ⟨hform, hG', hG''⟩ C hC hC2 C' hC' C'' hC'' hD hUC hEC
    have hCcard : C.card = C'.card + C''.card := by
      rw [← hUC, Finset.card_union_of_disjoint hD]
    simp only [Finset.mem_insert, Finset.mem_union] at hC
    rcases hC with rfl | hC | hC
    · have hC'_mem : C' ∈ (insert C (T' ∪ T'')).filter (fun D => D.card = C.card / 2) :=
        Finset.mem_filter.mpr ⟨hC', by omega⟩
      have hC''_mem : C'' ∈ (insert C (T' ∪ T'')).filter (fun D => D.card = C.card / 2) :=
        Finset.mem_filter.mpr ⟨hC'', by omega⟩
      rw [hch] at hC'_mem hC''_mem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hC'_mem hC''_mem
      rcases hC'_mem with rfl | rfl <;> rcases hC''_mem with rfl | rfl
      · have hbot := disjoint_self.mp hD
        have hne := isTree_nonempty hT' _ (isTree_root_mem hT')
        rw [hbot] at hne; exact absurd hne (by simp)
      · exact hform
      · rw [sys.form_symm]; exact hform
      · have hbot := disjoint_self.mp hD
        have hne := isTree_nonempty hT'' _ (isTree_root_mem hT'')
        rw [hbot] at hne; exact absurd hne (by simp)
    · have hCsub : C ⊆ A' := isTree_subset hT' C hC
      have hC'T' : C' ∈ T' := by
        rw [← hsub.1]
        exact Finset.mem_filter.mpr ⟨hC', (hUC ▸ Finset.subset_union_left).trans hCsub⟩
      have hC''T' : C'' ∈ T' := by
        rw [← hsub.1]
        exact Finset.mem_filter.mpr ⟨hC'', (hUC ▸ Finset.subset_union_right).trans hCsub⟩
      exact hG' C hC hC2 C' hC'T' C'' hC''T' hD hUC hEC
    · have hCsub : C ⊆ A'' := isTree_subset hT'' C hC
      have hC'T'' : C' ∈ T'' := by
        rw [← hsub.2]
        exact Finset.mem_filter.mpr ⟨hC', (hUC ▸ Finset.subset_union_left).trans hCsub⟩
      have hC''T'' : C'' ∈ T'' := by
        rw [← hsub.2]
        exact Finset.mem_filter.mpr ⟨hC'', (hUC ▸ Finset.subset_union_right).trans hCsub⟩
      exact hG'' C hC hC2 C' hC'T'' C'' hC''T'' hD hUC hEC

/-- The canonical product `B_T` for a tree `T` on `A` (well-defined and equal to `B_w`
for every `w` inducing `T` whenever `T` is good). -/
noncomputable def treeProd (sys : SignedTransSystem α G K)
    (A : Finset α) (T : Finset (Finset α)) : G :=
  if h : (treeOrderings A T).Nonempty then wordProd sys h.choose else 0

lemma treeSum_node_eq (sys : SignedTransSystem α G K)
    {A A' A'' : Finset α} {T' T'' : Finset (Finset α)}
    (hA : 2 ≤ A.card) (hDisj : Disjoint A' A'') (hU : A' ∪ A'' = A) (hEq : A'.card = A''.card)
    (hT' : IsTree A' T') (hT'' : IsTree A'' T'') :
    ∑ w ∈ treeOrderings A (insert A (T' ∪ T'')), wordProd sys w =
      (∑ w₁ ∈ treeOrderings A' T', wordProd sys w₁) *
        (∑ w₂ ∈ treeOrderings A'' T'', wordProd sys w₂) +
      (∑ w₂ ∈ treeOrderings A'' T'', wordProd sys w₂) *
        (∑ w₁ ∈ treeOrderings A' T', wordProd sys w₁) := by
  rw [treeOrderings_node_eq hA hDisj hU hEq hT' hT'',
    Finset.sum_union (treeOrderings_node_disjoint hA hDisj hU hEq),
    Finset.sum_image (fun x hx y hy h => treeOrderings_append_injOn hx hy h),
    Finset.sum_image (fun x hx y hy h => treeOrderings_append_injOn hx hy h),
    Finset.sum_product, Finset.sum_product]
  simp_rw [wordProd_append, ← Finset.mul_sum, ← Finset.sum_mul]

/-- **Lemma (`lem:treesum`)**: If `T` is a good tree on `A`, then `B_w = treeProd sys A T`
for all `w` inducing `T`, `treeProd sys A T` is a signed translation of class `b_A`,
and `∑ w ∈ treeOrderings A T, B_w = 2 ^ (A.card - 1) • treeProd sys A T`.
If `T` is not good, then `∑ w ∈ treeOrderings A T, B_w = 0`. -/
theorem treeSum_of_isGood (sys : SignedTransSystem α G K)
    {A : Finset α} {T : Finset (Finset α)} (hT : IsTree A T) (hG : IsGoodTree sys T) :
    sys.isSignedTrans (classSum sys A) (treeProd sys A T) ∧
    (∀ w ∈ treeOrderings A T, wordProd sys w = treeProd sys A T) ∧
    ∑ w ∈ treeOrderings A T, wordProd sys w =
      (2 ^ (A.card - 1) : ℕ) • treeProd sys A T := by
  have h_const : ∀ w ∈ treeOrderings A T,
      sys.isSignedTrans (classSum sys A) (wordProd sys w) ∧
      ∀ w' ∈ treeOrderings A T, wordProd sys w = wordProd sys w' := by
    induction hT with
    | leaf a =>
      intro w hw
      rw [mem_treeOrderings_iff] at hw
      have hwa : w = [a] := by
        have hlen : w.length = 1 := by
          rw [← List.toFinset_card_of_nodup hw.1, hw.2.1, Finset.card_singleton]
        obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp hlen
        simpa using hw.2.1
      subst hwa
      refine ⟨?_, ?_⟩
      · simpa [classSum, wordProd_singleton] using sys.isSignedTrans_B a
      · intro w' hw'
        rw [mem_treeOrderings_iff] at hw'
        have hw'a : w' = [a] := by
          have hlen : w'.length = 1 := by
            rw [← List.toFinset_card_of_nodup hw'.1, hw'.2.1, Finset.card_singleton]
          obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp hlen
          simpa using hw'.2.1
        rw [hw'a]
    | node A A' A'' T' T'' hA hDisj hU hEq hT' hT'' ih' ih'' =>
      rw [isGoodTree_node_iff sys hA hDisj hU hEq hT' hT''] at hG
      rcases hG with ⟨hform, hG', hG''⟩
      have hne' : (treeOrderings A' T').Nonempty := by
        rw [← Finset.card_pos, treeOrderings_card hT']
        positivity
      have hne'' : (treeOrderings A'' T'').Nonempty := by
        rw [← Finset.card_pos, treeOrderings_card hT'']
        positivity
      obtain ⟨w₀', hw₀'⟩ := hne'
      obtain ⟨w₀'', hw₀''⟩ := hne''
      have ih0' := ih' hG' w₀' hw₀'
      have ih0'' := ih'' hG'' w₀'' hw₀''
      have hcomm : wordProd sys w₀'' * wordProd sys w₀' =
          wordProd sys w₀' * wordProd sys w₀'' := by
        rw [sys.comm_law ih0'.1 ih0''.1, if_pos hform]
      intro w hw
      have hsumA : classSum sys A = classSum sys A' + classSum sys A'' := by
        simp only [classSum, ← hU, Finset.sum_union hDisj]
      have hw_cases := (treeOrderings_node_eq hA hDisj hU hEq hT' hT'') ▸ hw
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_product] at hw_cases
      have hw_eq0 : wordProd sys w = wordProd sys w₀' * wordProd sys w₀'' := by
        rcases hw_cases with
            ⟨⟨u₁, u₂⟩, ⟨hu1, hu2⟩, rfl⟩
            | ⟨⟨u₁, u₂⟩, ⟨hu1, hu2⟩, rfl⟩
        · rw [wordProd_append, ← ih0'.2 u₁ hu1, ← ih0''.2 u₂ hu2]
        · rw [wordProd_append, ← ih0''.2 u₁ hu1, ← ih0'.2 u₂ hu2, hcomm]
      refine ⟨?_, ?_⟩
      · rw [hw_eq0, hsumA]
        exact sys.isSignedTrans_mul ih0'.1 ih0''.1
      · intro w' hw'
        have hw'_cases := (treeOrderings_node_eq hA hDisj hU hEq hT' hT'') ▸ hw'
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_product] at hw'_cases
        have hw'_eq0 : wordProd sys w' = wordProd sys w₀' * wordProd sys w₀'' := by
          rcases hw'_cases with
              ⟨⟨v₁, v₂⟩, ⟨hv1, hv2⟩, rfl⟩
              | ⟨⟨v₁, v₂⟩, ⟨hv1, hv2⟩, rfl⟩
          · rw [wordProd_append, ← ih0'.2 v₁ hv1, ← ih0''.2 v₂ hv2]
          · rw [wordProd_append, ← ih0''.2 v₁ hv1, ← ih0'.2 v₂ hv2, hcomm]
        rw [hw_eq0, hw'_eq0]
  have hne : (treeOrderings A T).Nonempty := by
    rw [← Finset.card_pos, treeOrderings_card hT]
    positivity
  have hchoose : treeProd sys A T = wordProd sys hne.choose := by
    rw [treeProd, dif_pos hne]
  have h0 := h_const hne.choose hne.choose_spec
  refine ⟨hchoose ▸ h0.1, ?_, ?_⟩
  · intro w hw
    rw [hchoose]
    exact (h0.2 w hw).symm
  · have hsum : ∑ w ∈ treeOrderings A T, wordProd sys w =
        ∑ _w ∈ treeOrderings A T, treeProd sys A T := by
      refine Finset.sum_congr rfl ?_
      intro w hw
      rw [hchoose]
      exact (h0.2 w hw).symm
    rw [hsum, Finset.sum_const, treeOrderings_card hT]

theorem treeSum_of_not_isGood (sys : SignedTransSystem α G K)
    {A : Finset α} {T : Finset (Finset α)} (hT : IsTree A T) (hNG : ¬ IsGoodTree sys T) :
    ∑ w ∈ treeOrderings A T, wordProd sys w = 0 := by
  induction hT with
  | leaf a =>
    exact absurd (isGoodTree_leaf sys a) hNG
  | node A A' A'' T' T'' hA hDisj hU hEq hT' hT'' ih' ih'' =>
    rw [treeSum_node_eq sys hA hDisj hU hEq hT' hT'']
    rw [isGoodTree_node_iff sys hA hDisj hU hEq hT' hT''] at hNG
    by_cases hG' : IsGoodTree sys T'
    · by_cases hG'' : IsGoodTree sys T''
      · have hform : sys.form (classSum sys A') (classSum sys A'') ≠ 0 := by
          intro h0
          exact hNG ⟨h0, hG', hG''⟩
        obtain ⟨hST', -, hsum'⟩ := treeSum_of_isGood sys hT' hG'
        obtain ⟨hST'', -, hsum''⟩ := treeSum_of_isGood sys hT'' hG''
        rw [hsum', hsum'']
        have hcomm : treeProd sys A'' T'' * treeProd sys A' T' =
            -(treeProd sys A' T' * treeProd sys A'' T'') := by
          rw [sys.comm_law hST' hST'', if_neg hform]
        rw [smul_mul_assoc, mul_smul_comm, smul_smul, smul_mul_assoc, mul_smul_comm, smul_smul,
          mul_comm (2 ^ (A''.card - 1)) (2 ^ (A'.card - 1)), ← smul_add, hcomm,
          add_neg_cancel, smul_zero]
      · rw [ih'' hG'', mul_zero, zero_mul, add_zero]
    · rw [ih' hG', zero_mul, mul_zero, add_zero]

end TreeSum

section Forests

variable {α G K : Type*} [DecidableEq α] [Ring G] [AddCommGroup K]

/-- The binary digit sum `s_2(n)` (number of `1`s in the binary expansion of `n`). -/
def binaryDigitSum : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
    let m := n + 1
    (if m % 2 = 1 then 1 else 0) + binaryDigitSum (m / 2)

lemma binaryDigitSum_zero : binaryDigitSum 0 = 0 := by
  simp [binaryDigitSum]

lemma binaryDigitSum_pos_rec {n : ℕ} (hn : 0 < n) :
    binaryDigitSum n = (if n % 2 = 1 then 1 else 0) + binaryDigitSum (n / 2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [binaryDigitSum]

/-- The canonical list of powers of 2 summing to `n`, of length `binaryDigitSum n`. -/
def binSizes : ℕ → List ℕ
  | 0 => []
  | n + 1 =>
    let m := n + 1
    let rest := (binSizes (m / 2)).map (2 * ·)
    if m % 2 = 1 then rest ++ [1] else rest

lemma sum_map_two_mul (l : List ℕ) : (l.map (2 * ·)).sum = 2 * l.sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [ih]; omega

lemma binSizes_sum (n : ℕ) : (binSizes n).sum = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simp [binSizes]
    | succ k =>
      have hlt : (k + 1) / 2 < k + 1 := Nat.div_lt_self (by omega) (by omega)
      have ih' := ih ((k + 1) / 2) hlt
      simp only [binSizes]
      split_ifs with h
      · rw [List.sum_append, sum_map_two_mul, ih', List.sum_singleton]
        omega
      · rw [sum_map_two_mul, ih']
        omega

lemma binSizes_length (n : ℕ) : (binSizes n).length = binaryDigitSum n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simp [binSizes, binaryDigitSum]
    | succ k =>
      have hlt : (k + 1) / 2 < k + 1 := Nat.div_lt_self (by omega) (by omega)
      have ih' := ih ((k + 1) / 2) hlt
      rw [binaryDigitSum_pos_rec (by omega)]
      simp only [binSizes]
      split_ifs with h
      · simp only [List.length_append, List.length_map, List.length_singleton, ih']
        omega
      · simp only [List.length_map, ih']
        omega

lemma binSizes_pow_two (n : ℕ) : ∀ sz ∈ binSizes n, ∃ d : ℕ, sz = 2 ^ d := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simp [binSizes]
    | succ k =>
      have hlt : (k + 1) / 2 < k + 1 := Nat.div_lt_self (by omega) (by omega)
      have ih' := ih ((k + 1) / 2) hlt
      intro sz hsz
      simp only [binSizes] at hsz
      split_ifs at hsz
      · simp only [List.mem_append, List.mem_map, List.mem_singleton] at hsz
        rcases hsz with ⟨y, hy, rfl⟩ | rfl
        · obtain ⟨d, rfl⟩ := ih' y hy
          exact ⟨d + 1, by rw [pow_succ']⟩
        · exact ⟨0, by simp⟩
      · simp only [List.mem_map] at hsz
        obtain ⟨y, hy, rfl⟩ := hsz
        obtain ⟨d, rfl⟩ := ih' y hy
        exact ⟨d + 1, by rw [pow_succ']⟩

lemma binSizes_pow_two_self (d : ℕ) : binSizes (2 ^ d) = [2 ^ d] := by
  induction d with
  | zero =>
    rw [pow_zero]
    have h := binSizes.eq_2 0
    simp only [Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod, ite_true] at h
    simpa [binSizes.eq_1] using h
  | succ d ih =>
    have hpos : 0 < 2 ^ (d + 1) := by positivity
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    have hmod : 2 ^ (d + 1) % 2 = 0 := by rw [pow_succ']; omega
    have hdiv : 2 ^ (d + 1) / 2 = 2 ^ d := by rw [pow_succ']; omega
    have hpow : 2 * 2 ^ d = 2 ^ (d + 1) := by rw [pow_succ']
    have hrec := binSizes.eq_2 m
    rw [← Nat.succ_eq_add_one, ← hm] at hrec
    rw [hrec, hmod, hdiv, ih]
    simp [hpow]

/-- All binary trees on `A`. -/
noncomputable def allTrees (A : Finset α) : Finset (Finset (Finset α)) :=
  (orderings A).image inducedTree

lemma mem_allTrees_iff {A : Finset α} (hpow : ∃ d : ℕ, A.card = 2 ^ d)
    {T : Finset (Finset α)} : T ∈ allTrees A ↔ IsTree A T := by
  constructor
  · intro hT
    simp only [allTrees, Finset.mem_image, mem_orderings_iff] at hT
    obtain ⟨w, ⟨hnodup, hfin⟩, rfl⟩ := hT
    obtain ⟨d, hd⟩ := hpow
    have hlen : w.length = 2 ^ d := by rw [← List.toFinset_card_of_nodup hnodup, hfin, hd]
    simpa [hfin] using inducedTree_isTree_of_pow_two hnodup hlen
  · intro hT
    have hne : (treeOrderings A T).Nonempty := by
      rw [← Finset.card_pos, treeOrderings_card hT]
      positivity
    obtain ⟨w, hw⟩ := hne
    rw [mem_treeOrderings_iff] at hw
    simp only [allTrees, Finset.mem_image, mem_orderings_iff]
    exact ⟨w, ⟨hw.1, hw.2.1⟩, hw.2.2⟩

/-- A forest on `S` with block sizes `szs` is a list of pairs `(A_q, T_q)` partitioning `S`
where each `T_q` is a tree on `A_q` of size `sz_q`. -/
inductive IsForest :
    Finset α → List ℕ → List (Finset α × Finset (Finset α)) → Prop where
  | nil : IsForest ∅ [] []
  | cons (S A R : Finset α) (sz : ℕ) (szs : List ℕ)
      (T : Finset (Finset α)) (Φ : List (Finset α × Finset (Finset α))) :
      Disjoint A R → A ∪ R = S → A.card = sz → IsTree A T → IsForest R szs Φ →
      IsForest S (sz :: szs) ((A, T) :: Φ)

/-- The `Finset` of all forests on `S` with block sizes `szs`. -/
noncomputable def allForests (S : Finset α) :
    List ℕ → Finset (List (Finset α × Finset (Finset α)))
  | [] => if S = ∅ then {[]} else ∅
  | sz :: szs =>
    (S.powersetCard sz).biUnion fun A =>
      (allTrees A).biUnion fun T =>
        (allForests (S \ A) szs).image (fun Φ => (A, T) :: Φ)

lemma mem_allForests_iff {S : Finset α} {szs : List ℕ}
    (hpow : ∀ sz ∈ szs, ∃ d : ℕ, sz = 2 ^ d)
    {Φ : List (Finset α × Finset (Finset α))} :
    Φ ∈ allForests S szs ↔ IsForest S szs Φ := by
  induction szs generalizing S Φ with
  | nil =>
    simp only [allForests]
    split_ifs with hS
    · subst hS
      simp only [Finset.mem_singleton]
      constructor
      · rintro rfl; exact IsForest.nil
      · intro hF; cases hF; rfl
    · simp only [Finset.notMem_empty, false_iff]
      intro hF; cases hF; exact hS rfl
  | cons sz szs ih =>
    simp only [allForests, Finset.mem_biUnion, Finset.mem_powersetCard, Finset.mem_image]
    have hpow_sz : ∃ d : ℕ, sz = 2 ^ d := hpow sz (List.mem_cons_self)
    have hpow_szs : ∀ s ∈ szs, ∃ d : ℕ, s = 2 ^ d :=
      fun s hs => hpow s (List.mem_cons_of_mem sz hs)
    constructor
    · rintro ⟨A, ⟨hAS, hAcard⟩, T, hT, Φ', hΦ', rfl⟩
      rw [mem_allTrees_iff (hAcard ▸ hpow_sz)] at hT
      rw [ih hpow_szs] at hΦ'
      exact IsForest.cons S A (S \ A) sz szs T Φ'
        disjoint_sdiff_self_right (Finset.union_sdiff_of_subset hAS) hAcard hT hΦ'
    · intro hF
      cases hF with
      | cons _ A R _ _ T Φ' hDisj hU hAcard hT hΦ' =>
        have hAS : A ⊆ S := hU ▸ Finset.subset_union_left
        have hR : R = S \ A := by
          rw [← hU, Finset.union_sdiff_cancel_left hDisj]
        refine ⟨A, ⟨hAS, hAcard⟩, T, ?_, Φ', ?_, rfl⟩
        · exact (mem_allTrees_iff (hAcard ▸ hpow_sz)).mpr hT
        · rw [ih hpow_szs, ← hR]; exact hΦ'

/-- A forest is **good** if every tree in it is good. -/
def IsGoodForest (sys : SignedTransSystem α G K)
    (Φ : List (Finset α × Finset (Finset α))) : Prop :=
  ∀ p ∈ Φ, IsGoodTree sys p.2

noncomputable scoped instance (sys : SignedTransSystem α G K) :
    DecidablePred (IsGoodForest sys) :=
  Classical.decPred _

/-- The product `B_Φ = B_{T_1} ⋯ B_{T_r}` of a forest `Φ`. -/
noncomputable def forestProd (sys : SignedTransSystem α G K)
    (Φ : List (Finset α × Finset (Finset α))) : G :=
  (Φ.map (fun p => treeProd sys p.1 p.2)).prod

lemma forestProd_nil (sys : SignedTransSystem α G K) : forestProd sys [] = 1 := by
  simp [forestProd]

lemma forestProd_cons (sys : SignedTransSystem α G K)
    (A : Finset α) (T : Finset (Finset α))
    (Φ : List (Finset α × Finset (Finset α))) :
    forestProd sys ((A, T) :: Φ) = treeProd sys A T * forestProd sys Φ := by
  simp [forestProd]

lemma isGoodForest_cons_iff (sys : SignedTransSystem α G K)
    (A : Finset α) (T : Finset (Finset α))
    (Φ : List (Finset α × Finset (Finset α))) :
    IsGoodForest sys ((A, T) :: Φ) ↔ IsGoodTree sys T ∧ IsGoodForest sys Φ := by
  simp [IsGoodForest]

lemma isSignedTrans_forestProd (sys : SignedTransSystem α G K)
    {S : Finset α} {szs : List ℕ} {Φ : List (Finset α × Finset (Finset α))}
    (hF : IsForest S szs Φ) (hGF : IsGoodForest sys Φ) :
    sys.isSignedTrans (classSum sys S) (forestProd sys Φ) := by
  induction hF with
  | nil =>
    simpa [classSum, forestProd_nil] using sys.isSignedTrans_one
  | cons S A R sz szs T Φ' hDisj hU _ hT _ ih =>
    rw [isGoodForest_cons_iff] at hGF
    have hST : sys.isSignedTrans (classSum sys A) (treeProd sys A T) :=
      (treeSum_of_isGood sys hT hGF.1).1
    have hsum : classSum sys S = classSum sys A + classSum sys R := by
      simp only [classSum, ← hU, Finset.sum_union hDisj]
    rw [hsum, forestProd_cons]
    exact sys.isSignedTrans_mul hST (ih hGF.2)

lemma orderings_split_eq (S : Finset α) {sz : ℕ} (hsz : sz ≤ S.card) :
    orderings S = (S.powersetCard sz).biUnion fun A =>
      (orderings A ×ˢ orderings (S \ A)).image (fun p => p.1 ++ p.2) := by
  ext w
  simp only [mem_orderings_iff, Finset.mem_biUnion, Finset.mem_powersetCard,
    Finset.mem_image, Finset.mem_product]
  constructor
  · rintro ⟨hw_nodup, hw_fin⟩
    have hw_len : w.length = S.card := by rw [← hw_fin, List.toFinset_card_of_nodup hw_nodup]
    set u := w.take sz
    set v := w.drop sz
    have hw_app : u ++ v = w := List.take_append_drop sz w
    have hnodup_uv : (u ++ v).Nodup := hw_app ▸ hw_nodup
    have hnodup_u : u.Nodup := hnodup_uv.of_append_left
    have hnodup_v : v.Nodup := hnodup_uv.of_append_right
    have hdisj_uv : Disjoint u.toFinset v.toFinset := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact List.disjoint_of_nodup_append hnodup_uv
        (List.mem_toFinset.mp hx1) (List.mem_toFinset.mp hx2)
    have hU_uv : u.toFinset ∪ v.toFinset = S := by
      rw [← List.toFinset_append, hw_app, hw_fin]
    have hsub_u : u.toFinset ⊆ S := hU_uv ▸ Finset.subset_union_left
    have hcard_u : u.toFinset.card = sz := by
      rw [List.toFinset_card_of_nodup hnodup_u, List.length_take, hw_len]
      exact min_eq_left hsz
    have hv_fin : v.toFinset = S \ u.toFinset := by
      rw [← hU_uv, Finset.union_sdiff_cancel_left hdisj_uv]
    exact ⟨u.toFinset, ⟨hsub_u, hcard_u⟩, (u, v),
      ⟨⟨hnodup_u, rfl⟩, ⟨hnodup_v, hv_fin⟩⟩, hw_app⟩
  · rintro ⟨A, ⟨hAS, _⟩, ⟨u, v⟩,
      ⟨⟨hu_nodup, hu_fin⟩, ⟨hv_nodup, hv_fin⟩⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · refine List.nodup_append.mpr ⟨hu_nodup, hv_nodup, ?_⟩
      intro x hx1 y hx2 heq
      subst heq
      rw [← List.mem_toFinset, hu_fin] at hx1
      rw [← List.mem_toFinset, hv_fin] at hx2
      exact (Finset.mem_sdiff.mp hx2).2 hx1
    · rw [List.toFinset_append, hu_fin, hv_fin, Finset.union_sdiff_of_subset hAS]

lemma orderings_split_sum (sys : SignedTransSystem α G K) (S : Finset α) {sz : ℕ}
    (hsz : sz ≤ S.card) :
    ∑ w ∈ orderings S, wordProd sys w =
      ∑ A ∈ S.powersetCard sz,
        (∑ u ∈ orderings A, wordProd sys u) *
        (∑ v ∈ orderings (S \ A), wordProd sys v) := by
  rw [orderings_split_eq S hsz, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl ?_
    intro A hA
    have hAcard : A.card = sz := (Finset.mem_powersetCard.mp hA).2
    rw [Finset.sum_image, Finset.sum_product]
    · simp_rw [wordProd_append, ← Finset.mul_sum, ← Finset.sum_mul]
    · rintro ⟨u₁, u₂⟩ hu ⟨v₁, v₂⟩ hv happ
      dsimp only at happ
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, mem_orderings_iff] at hu hv
      have hlen1 : u₁.length = sz := by
        rw [← hAcard, ← hu.1.2, List.toFinset_card_of_nodup hu.1.1]
      have hlen2 : v₁.length = sz := by
        rw [← hAcard, ← hv.1.2, List.toFinset_card_of_nodup hv.1.1]
      have hu1v1 : u₁ = v₁ := by
        have htake := congrArg (List.take sz) happ
        rw [← hlen1, List.take_left] at htake
        conv_rhs at htake => rw [hlen1, ← hlen2, List.take_left]
        exact htake
      subst hu1v1
      have hu2v2 : u₂ = v₂ := (List.append_right_inj u₁).mp happ
      subst hu2v2
      rfl
  · intro A₁ hA1 A₂ hA2 hne
    rw [Function.onFun, Finset.disjoint_left]
    rintro w hw1 hw2
    simp only [Finset.mem_image, Finset.mem_product, mem_orderings_iff] at hw1 hw2
    obtain ⟨⟨u₁, u₂⟩, ⟨⟨hu1, hu1_fin⟩, _⟩, rfl⟩ := hw1
    obtain ⟨⟨v₁, v₂⟩, ⟨⟨hv1, hv1_fin⟩, _⟩, happ⟩ := hw2
    dsimp only at happ
    have hcard1 : A₁.card = sz := (Finset.mem_powersetCard.mp hA1).2
    have hcard2 : A₂.card = sz := (Finset.mem_powersetCard.mp hA2).2
    have hlen1 : u₁.length = sz := by
      rw [← hcard1, ← hu1_fin, List.toFinset_card_of_nodup hu1]
    have hlen2 : v₁.length = sz := by
      rw [← hcard2, ← hv1_fin, List.toFinset_card_of_nodup hv1]
    have hu1v1 : u₁ = v₁ := by
      have htake := congrArg (List.take sz) happ
      rw [← hlen1, List.take_left] at htake
      conv_lhs at htake => rw [hlen1, ← hlen2, List.take_left]
      exact htake.symm
    apply hne
    rw [← hu1_fin, ← hv1_fin, hu1v1]

lemma orderings_sum_by_trees (sys : SignedTransSystem α G K) {A : Finset α}
    (hpow : ∃ d : ℕ, A.card = 2 ^ d) :
    ∑ u ∈ orderings A, wordProd sys u =
      (2 ^ (A.card - 1) : ℕ) •
        ∑ T ∈ (allTrees A).filter (IsGoodTree sys), treeProd sys A T := by
  have hfib : ∑ u ∈ orderings A, wordProd sys u =
      ∑ T ∈ allTrees A, ∑ u ∈ (orderings A).filter (fun u => inducedTree u = T),
        wordProd sys u := by
    refine (Finset.sum_fiberwise_of_maps_to (g := inducedTree) ?_ _).symm
    intro u hu
    exact Finset.mem_image_of_mem inducedTree hu
  rw [hfib]
  have htrees : ∀ T ∈ allTrees A,
      ∑ u ∈ (orderings A).filter (fun u => inducedTree u = T), wordProd sys u =
        if IsGoodTree sys T then (2 ^ (A.card - 1) : ℕ) • treeProd sys A T else 0 := by
    intro T hT
    rw [mem_allTrees_iff hpow] at hT
    change ∑ u ∈ treeOrderings A T, wordProd sys u = _
    split_ifs with hG
    · exact (treeSum_of_isGood sys hT hG).2.2
    · exact treeSum_of_not_isGood sys hT hG
  have hcongr : (∑ T ∈ allTrees A,
      ∑ u ∈ (orderings A).filter (fun u => inducedTree u = T), wordProd sys u) =
      ∑ T ∈ allTrees A,
        if IsGoodTree sys T then (2 ^ (A.card - 1) : ℕ) • treeProd sys A T else 0 :=
    Finset.sum_congr rfl htrees
  rw [hcongr, ← Finset.sum_filter, Finset.smul_sum]

lemma allForests_cons_sum (sys : SignedTransSystem α G K) (S : Finset α)
    (sz : ℕ) (szs : List ℕ) :
    ∑ Φ ∈ (allForests S (sz :: szs)).filter (IsGoodForest sys), forestProd sys Φ =
      ∑ A ∈ S.powersetCard sz,
        (∑ T ∈ (allTrees A).filter (IsGoodTree sys), treeProd sys A T) *
        (∑ Φ' ∈ (allForests (S \ A) szs).filter (IsGoodForest sys), forestProd sys Φ') := by
  simp only [allForests]
  rw [Finset.filter_biUnion, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl ?_
    intro A _
    rw [Finset.filter_biUnion, Finset.sum_biUnion]
    · simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm, Finset.sum_filter]
      refine Finset.sum_congr rfl ?_
      intro T _
      by_cases hGT : IsGoodTree sys T
      · rw [if_pos hGT]
        have hfilt : ((allForests (S \ A) szs).image (fun Φ => (A, T) :: Φ)).filter
            (IsGoodForest sys) =
            ((allForests (S \ A) szs).filter (IsGoodForest sys)).image
              (fun Φ => (A, T) :: Φ) := by
          ext Φ
          simp only [Finset.mem_filter, Finset.mem_image]
          constructor
          · rintro ⟨⟨Φ', hΦ', rfl⟩, hGF⟩
            rw [isGoodForest_cons_iff] at hGF
            exact ⟨Φ', ⟨hΦ', hGF.2⟩, rfl⟩
          · rintro ⟨Φ', ⟨hΦ', hGF'⟩, rfl⟩
            exact ⟨⟨Φ', hΦ', rfl⟩,
              (isGoodForest_cons_iff sys A T Φ').mpr ⟨hGT, hGF'⟩⟩
        rw [hfilt, Finset.sum_image]
        · refine Finset.sum_congr rfl ?_
          intro Φ _
          rw [forestProd_cons]
        · intro x _ y _ hxy
          exact List.cons.inj hxy |>.2
      · rw [if_neg hGT]
        have hfilt : ((allForests (S \ A) szs).image (fun Φ => (A, T) :: Φ)).filter
            (IsGoodForest sys) = ∅ := by
          ext Φ
          simp only [Finset.mem_filter, Finset.mem_image, Finset.notMem_empty, iff_false,
            not_and]
          rintro ⟨Φ', _, rfl⟩ hGF
          rw [isGoodForest_cons_iff] at hGF
          exact hGT hGF.1
        rw [hfilt, Finset.sum_empty]
    · intro T₁ _ T₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      rintro Φ h1 h2
      simp only [Finset.mem_filter, Finset.mem_image] at h1 h2
      obtain ⟨⟨Φ₁, _, rfl⟩, _⟩ := h1
      obtain ⟨⟨Φ₂, _, happ⟩, _⟩ := h2
      exact hne (Prod.ext_iff.mp (List.cons.inj happ).1).2.symm
  · intro A₁ _ A₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    rintro Φ h1 h2
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image] at h1 h2
    obtain ⟨⟨T₁, _, Φ₁, _, rfl⟩, _⟩ := h1
    obtain ⟨⟨T₂, _, Φ₂, _, happ⟩, _⟩ := h2
    exact hne (Prod.ext_iff.mp (List.cons.inj happ).1).1.symm

lemma forestSum_eq_aux (sys : SignedTransSystem α G K) :
    ∀ (szs : List ℕ) (S : Finset α),
      (∀ sz ∈ szs, ∃ d : ℕ, sz = 2 ^ d) → szs.sum = S.card →
      ∑ w ∈ orderings S, wordProd sys w =
        (2 ^ (S.card - szs.length) : ℕ) •
          ∑ Φ ∈ (allForests S szs).filter (IsGoodForest sys), forestProd sys Φ
  | [], S, _, hsum => by
    have hS : S = ∅ := Finset.card_eq_zero.mp hsum.symm
    subst hS
    have hord : orderings (∅ : Finset α) = {[]} := by
      ext w
      simp [mem_orderings_iff]
      intro hw; subst hw; exact List.nodup_nil
    rw [hord, Finset.sum_singleton, wordProd_nil]
    have hfilt : (allForests (∅ : Finset α) []).filter (IsGoodForest sys) = {[]} := by
      ext x
      simp only [allForests, ite_true, Finset.mem_filter, Finset.mem_singleton, IsGoodForest]
      exact ⟨fun h => h.1, fun hx => ⟨hx, by subst hx; simp⟩⟩
    rw [hfilt, Finset.sum_singleton, forestProd_nil, List.length_nil, Finset.card_empty,
      Nat.sub_zero, pow_zero, one_smul]
  | sz :: szs, S, hpow, hsum => by
    have hpow_sz : ∃ d : ℕ, sz = 2 ^ d := hpow sz List.mem_cons_self
    have hpow_szs : ∀ s ∈ szs, ∃ d : ℕ, s = 2 ^ d :=
      fun s hs => hpow s (List.mem_cons_of_mem sz hs)
    have hsz_pos : 1 ≤ sz := by
      obtain ⟨d, rfl⟩ := hpow_sz
      exact Nat.one_le_pow d 2 (by omega)
    have hsz_le : sz ≤ S.card := by
      simp only [List.sum_cons] at hsum
      omega
    rw [orderings_split_sum sys S hsz_le]
    have h_inner : ∀ A ∈ S.powersetCard sz,
        (∑ u ∈ orderings A, wordProd sys u) * (∑ v ∈ orderings (S \ A), wordProd sys v) =
          (2 ^ (S.card - (sz :: szs).length) : ℕ) •
            ((∑ T ∈ (allTrees A).filter (IsGoodTree sys), treeProd sys A T) *
              (∑ Φ' ∈ (allForests (S \ A) szs).filter (IsGoodForest sys),
                forestProd sys Φ')) := by
      intro A hA
      obtain ⟨hAS, hAcard⟩ := Finset.mem_powersetCard.mp hA
      have hcard_diff : szs.sum = (S \ A).card := by
        rw [Finset.card_sdiff_of_subset hAS]
        simp only [List.sum_cons] at hsum
        omega
      have ih := forestSum_eq_aux sys szs (S \ A) hpow_szs hcard_diff
      rw [orderings_sum_by_trees sys (hAcard ▸ hpow_sz), ih, hAcard]
      rw [smul_mul_assoc, mul_smul_comm, smul_smul]
      congr 1
      have hszs_len : szs.length ≤ szs.sum := by
        clear ih hcard_diff hAcard hAS hA hpow_sz hsz_le hsz_pos hsum hpow S A
        induction szs with
        | nil => simp
        | cons s t ih_t =>
          have hs : 1 ≤ s := by
            obtain ⟨d, rfl⟩ := hpow_szs s List.mem_cons_self
            exact Nat.one_le_pow d 2 (by omega)
          have ht := ih_t (fun x hx => hpow_szs x (List.mem_cons_of_mem s hx))
          simp only [List.length_cons, List.sum_cons]
          omega
      rw [← pow_add]
      congr 1
      simp only [List.length_cons, List.sum_cons] at hsum ⊢
      omega
    rw [Finset.sum_congr rfl h_inner, ← Finset.smul_sum, ← allForests_cons_sum]

/-- **Corollary (`cor:forestsum`)**: For any nonempty label set `S` of size `k` with
binary digit sum `r = binaryDigitSum k`,
`∑_{w ordering S} B_w = 2 ^ (k - r) • ∑_{Φ good forest on S} B_Φ`. -/
theorem forestSum_eq (sys : SignedTransSystem α G K) (S : Finset α) :
    ∑ w ∈ orderings S, wordProd sys w =
      (2 ^ (S.card - binaryDigitSum S.card) : ℕ) •
        ∑ Φ ∈ (allForests S (binSizes S.card)).filter (IsGoodForest sys),
          forestProd sys Φ := by
  rw [← binSizes_length S.card]
  exact forestSum_eq_aux sys (binSizes S.card) S (binSizes_pow_two S.card) (binSizes_sum S.card)

end Forests

section Valuations

lemma binaryDigitSum_le_self (n : ℕ) : binaryDigitSum n ≤ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simp [binaryDigitSum_zero]
    | succ k =>
      have hlt : (k + 1) / 2 < k + 1 := Nat.div_lt_self (by omega) (by omega)
      have ih' := ih ((k + 1) / 2) hlt
      rw [binaryDigitSum_pos_rec (by omega)]
      split_ifs <;> omega

lemma binaryDigitSum_le_of_lt_pow_two {m t : ℕ} (hm : m < 2 ^ t) :
    binaryDigitSum m ≤ t := by
  induction t generalizing m with
  | zero =>
    have hm0 : m = 0 := by simp at hm; omega
    subst hm0
    simp [binaryDigitSum_zero]
  | succ t ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · simp [binaryDigitSum_zero]
    · rw [binaryDigitSum_pos_rec hmpos]
      have hdiv : m / 2 < 2 ^ t := by rw [pow_succ'] at hm; omega
      have ih' := ih hdiv
      split_ifs <;> omega

lemma binaryDigitSum_le_pred_of_lt_pow_two_sub_one {m t : ℕ} (ht : 1 ≤ t)
    (hm : m < 2 ^ t - 1) : binaryDigitSum m ≤ t - 1 := by
  induction t generalizing m with
  | zero => omega
  | succ t ih =>
    rcases Nat.eq_zero_or_pos t with rfl | htpos
    · have hm0 : m = 0 := by simp at hm; omega
      subst hm0
      simp [binaryDigitSum_zero]
    · rcases Nat.eq_zero_or_pos m with rfl | hmpos
      · simp [binaryDigitSum_zero]
      · rw [binaryDigitSum_pos_rec hmpos]
        split_ifs with hmod
        · have hdiv : m / 2 < 2 ^ t - 1 := by
            rw [pow_succ'] at hm
            omega
          have ih' := ih htpos hdiv
          omega
        · have hdiv : m / 2 < 2 ^ t := by
            rw [pow_succ'] at hm
            omega
          have := binaryDigitSum_le_of_lt_pow_two hdiv
          omega

/-- **Legendre's formula** for `p = 2`: `padicValNat 2 n! + s_2(n) = n`. -/
theorem padicValNat_two_factorial (n : ℕ) :
    padicValNat 2 n.factorial + binaryDigitSum n = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simp [binaryDigitSum_zero]
    | succ k =>
      set m := k + 1
      have hlt : m / 2 < m := Nat.div_lt_self (by omega) (by omega)
      have ih' := ih (m / 2) hlt
      have hlog1 : Nat.log 2 m < m + 2 :=
        lt_of_le_of_lt (Nat.log_le_self 2 m) (by omega)
      have hlog2 : Nat.log 2 (m / 2) < m + 1 :=
        lt_of_le_of_lt (Nat.log_le_self 2 (m / 2)) (by omega)
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have h1 := padicValNat_factorial (p := 2) (n := m) (b := m + 2) hlog1
      have h2 := padicValNat_factorial (p := 2) (n := m / 2) (b := m + 1) hlog2
      have hsplit : ∑ i ∈ Finset.Ico 1 (m + 2), m / 2 ^ i =
          m / 2 ^ 1 + ∑ i ∈ Finset.Ico 2 (m + 2), m / 2 ^ i :=
        Finset.sum_eq_sum_Ico_succ_bot (by omega) (fun i => m / 2 ^ i)
      have hshift : ∑ i ∈ Finset.Ico 2 (m + 2), m / 2 ^ i =
          ∑ j ∈ Finset.Ico 1 (m + 1), (m / 2) / 2 ^ j := by
        rw [show Finset.Ico 2 (m + 2) = Finset.Ico (1 + 1) (m + 1 + 1) from rfl,
          ← Finset.sum_Ico_add' (fun i => m / 2 ^ i) 1 (m + 1) 1]
        refine Finset.sum_congr rfl ?_
        intro j _
        rw [pow_succ', Nat.div_div_eq_div_mul]
      have hfac : padicValNat 2 m.factorial = m / 2 + padicValNat 2 (m / 2).factorial := by
        rw [h1, hsplit, hshift, ← h2, pow_one]
      rw [hfac, binaryDigitSum_pos_rec (by omega)]
      split_ifs <;> omega

lemma padicValNat_two_sub_eq (k : ℕ) (hk : 1 ≤ k) :
    padicValNat 2 k ≤ k - binaryDigitSum k ∧
    (k - binaryDigitSum k : ℕ) - padicValNat 2 k = k - 1 - binaryDigitSum (k - 1) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h1 := padicValNat_two_factorial k
  have h2 := padicValNat_two_factorial (k - 1)
  have hfac : k.factorial = k * (k - 1).factorial :=
    (Nat.mul_factorial_pred (by omega : k ≠ 0)).symm
  have hmul : padicValNat 2 k.factorial =
      padicValNat 2 k + padicValNat 2 (k - 1).factorial := by
    rw [hfac]
    exact padicValNat.mul (by omega) (Nat.factorial_ne_zero (k - 1))
  omega

private lemma padicValRat_intCast_nonneg (c : ℤ) :
    0 ≤ padicValRat 2 (c : ℚ) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [padicValRat.of_int]
  exact Int.natCast_nonneg _

private lemma padicValRat_neg_one_pow (m : ℕ) :
    padicValRat 2 ((-1 : ℚ) ^ m) = 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [padicValRat.pow (-1 : ℚ), padicValRat.neg, padicValRat.one, mul_zero]

private lemma padicValRat_two_pow (m : ℕ) :
    padicValRat 2 ((2 : ℚ) ^ m) = (m : ℤ) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [padicValRat.pow (2 : ℚ), show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num,
    padicValRat.of_nat, padicValNat.self one_lt_two, Nat.cast_one, mul_one]

variable {α G K : Type*} [DecidableEq α] [Ring G] [AddCommGroup K]

/-- **Proposition (`prop:proper`)**: If `1 ≤ k < 2 ^ (s - 1)` and `tr(B_Φ) ∈ {0, 2^s, -2^s}`
for every signed translation `B_Φ`, then `L_S = 0` or `ν₂(L_S) ≥ k`. -/
theorem proper_label_set_valuation (sys : SignedTransSystem α G K)
    (tr : G →+ ℚ) (s : ℕ) (hs : 2 ≤ s)
    (htr : ∀ κ X, sys.isSignedTrans κ X →
      tr X = 0 ∨ tr X = (2 : ℚ) ^ s ∨ tr X = -((2 : ℚ) ^ s))
    (S : Finset α) (hS_pos : 1 ≤ S.card) (hS_lt : S.card < 2 ^ (s - 1)) :
    let L_S : ℚ := ((-1 : ℚ) ^ (S.card - 1) / (2 * S.card)) *
      ∑ w ∈ orderings S, tr (wordProd sys w)
    L_S = 0 ∨ (S.card : ℤ) ≤ padicValRat 2 L_S := by
  intro L_S
  set k := S.card
  set r := binaryDigitSum k
  set goodForests := (allForests S (binSizes k)).filter (IsGoodForest sys)
  have hforest := forestSum_eq sys S
  have htr_sum : ∑ w ∈ orderings S, tr (wordProd sys w) =
      (2 ^ (k - r) : ℚ) * ∑ Φ ∈ goodForests, tr (forestProd sys Φ) := by
    rw [← map_sum tr, hforest, map_nsmul, nsmul_eq_mul, map_sum]
    norm_cast
  have hΦ_int : ∀ Φ ∈ goodForests,
      ∃ c : ℤ, tr (forestProd sys Φ) = (c : ℚ) * (2 : ℚ) ^ s := by
    intro Φ hΦ
    rw [Finset.mem_filter] at hΦ
    have hF : IsForest S (binSizes k) Φ :=
      (mem_allForests_iff (binSizes_pow_two k)).mp hΦ.1
    have hST := isSignedTrans_forestProd sys hF hΦ.2
    rcases htr (classSum sys S) (forestProd sys Φ) hST with h0 | hpos | hneg
    · exact ⟨0, by simp [h0]⟩
    · exact ⟨1, by simp [hpos]⟩
    · exact ⟨-1, by simp [hneg]⟩
  choose c hc using hΦ_int
  set C : ℤ := ∑ Φ ∈ goodForests.attach, c Φ.1 Φ.2
  have hsum_C : ∑ Φ ∈ goodForests, tr (forestProd sys Φ) = (C : ℚ) * (2 : ℚ) ^ s := by
    rw [← Finset.sum_attach goodForests (fun Φ => tr (forestProd sys Φ))]
    calc
      ∑ Φ ∈ goodForests.attach, tr (forestProd sys Φ.1)
        = ∑ Φ ∈ goodForests.attach, (c Φ.1 Φ.2 : ℚ) * (2 : ℚ) ^ s := by
          refine Finset.sum_congr rfl ?_
          intro Φ _
          exact hc Φ.1 Φ.2
      _ = (∑ Φ ∈ goodForests.attach, (c Φ.1 Φ.2 : ℚ)) * (2 : ℚ) ^ s := by
          rw [← Finset.sum_mul]
      _ = (C : ℚ) * (2 : ℚ) ^ s := by
          push_cast [C]; rfl
  by_cases hC0 : C = 0
  · left
    simp only [L_S, htr_sum, hsum_C, hC0, Int.cast_zero, zero_mul, mul_zero]
  · right
    have hk_ne : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hC_ne : (C : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hC0
    have hL_eq : L_S =
        ((-1 : ℚ) ^ (k - 1) * (C : ℚ) * (2 : ℚ) ^ (k - r + s - 1)) / (k : ℚ) := by
      have hs1 : 1 ≤ s := by omega
      have hpow_eq : (2 : ℚ) ^ (k - r) * (2 : ℚ) ^ s / 2 = (2 : ℚ) ^ (k - r + s - 1) := by
        rw [← pow_add]
        have hexp : k - r + s = (k - r + s - 1) + 1 := by omega
        conv_lhs => rw [hexp, pow_succ]
        ring
      calc
        L_S = ((-1 : ℚ) ^ (k - 1) / (2 * k)) *
            ((2 : ℚ) ^ (k - r) * ((C : ℚ) * (2 : ℚ) ^ s)) := by
          simp only [L_S, htr_sum, hsum_C, k]
        _ = (-1 : ℚ) ^ (k - 1) * (C : ℚ) * ((2 : ℚ) ^ (k - r) * (2 : ℚ) ^ s / 2) / k := by
          field_simp [hk_ne]
        _ = ((-1 : ℚ) ^ (k - 1) * (C : ℚ) * (2 : ℚ) ^ (k - r + s - 1)) / k := by
          rw [hpow_eq]
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hnum_ne : (-1 : ℚ) ^ (k - 1) * (C : ℚ) * (2 : ℚ) ^ (k - r + s - 1) ≠ 0 := by
      positivity
    rw [hL_eq, padicValRat.div hnum_ne hk_ne,
      padicValRat.mul (mul_ne_zero (pow_ne_zero _ (by norm_num)) hC_ne) (by positivity),
      padicValRat.mul (pow_ne_zero _ (by norm_num)) hC_ne,
      padicValRat_neg_one_pow, padicValRat_two_pow, zero_add]
    have hC_val : 0 ≤ padicValRat 2 (C : ℚ) := padicValRat_intCast_nonneg C
    have hk_val : padicValRat 2 (k : ℚ) = (padicValNat 2 k : ℤ) := padicValRat.of_nat
    have hdig : binaryDigitSum (k - 1) ≤ s - 2 := by
      have h1 : 1 ≤ s - 1 := by omega
      have h2 : k - 1 < 2 ^ (s - 1) - 1 := by omega
      simpa [show s - 1 - 1 = s - 2 from by omega] using
        binaryDigitSum_le_pred_of_lt_pow_two_sub_one h1 h2
    have hleg := padicValNat_two_sub_eq k hS_pos
    have hleg1 : padicValNat 2 k ≤ k - r := hleg.1
    have hleg2 : (k - r) - padicValNat 2 k = k - 1 - binaryDigitSum (k - 1) := hleg.2
    have hr_le : r ≤ k := binaryDigitSum_le_self k
    have hk1_le : binaryDigitSum (k - 1) ≤ k - 1 := binaryDigitSum_le_self (k - 1)
    have hnat_ineq : k + padicValNat 2 k ≤ k - r + s - 1 := by omega
    rw [hk_val]
    omega

/-- **Proposition (`prop:fullformula`)**: When `b_{[M]} = 0` (`classSum sys S = 0`) and
`S.card = M = 2 ^ (s - 1)`, each good tree `T` on `S` has `treeProd sys S T = ε_T` with
`ε_T ∈ {1, -1}`, and `L_S = (-1)^(M-1) * 2^(M-1) * ∑_{T good} ε_T`.
If the number of good trees is odd, then `L_S ≠ 0` and `ν₂(L_S) = M - 1`. -/
theorem full_label_set_formula (sys : SignedTransSystem α G K)
    (tr : G →+ ℚ) (s : ℕ) (hs : 1 ≤ s)
    (htr_one : tr 1 = (2 : ℚ) ^ s)
    (hzero : ∀ {X : G}, sys.isSignedTrans 0 X → X = 1 ∨ X = -1)
    (S : Finset α) (hScard : S.card = 2 ^ (s - 1)) (hclass : classSum sys S = 0) :
    let M := S.card
    let goodTrees := (allTrees S).filter (IsGoodTree sys)
    let L_S : ℚ := ((-1 : ℚ) ^ (M - 1) / (2 * M)) *
      ∑ w ∈ orderings S, tr (wordProd sys w)
    ∃ ε : Finset (Finset α) → ℤ,
      (∀ T ∈ goodTrees, ε T = 1 ∨ ε T = -1) ∧
      L_S = (-1 : ℚ) ^ (M - 1) * (2 : ℚ) ^ (M - 1) * ∑ T ∈ goodTrees, (ε T : ℚ) := by
  intro M goodTrees L_S
  have hε_ex : ∀ T ∈ goodTrees, ∃ e : ℤ,
      (e = 1 ∨ e = -1) ∧ tr (treeProd sys S T) = (e : ℚ) * (2 : ℚ) ^ s := by
    intro T hT
    have hT' := Finset.mem_filter.mp hT
    have hIsTree : IsTree S T := (mem_allTrees_iff ⟨s - 1, hScard⟩).mp hT'.1
    have hST := (treeSum_of_isGood sys hIsTree hT'.2).1
    rw [hclass] at hST
    rcases hzero hST with h1 | hm1
    · exact ⟨1, Or.inl rfl, by simp [h1, htr_one]⟩
    · exact ⟨-1, Or.inr rfl, by simp [hm1, map_neg, htr_one]⟩
  let ε : Finset (Finset α) → ℤ := fun T =>
    if h : T ∈ goodTrees then Classical.choose (hε_ex T h) else 1
  have hε : ∀ T ∈ goodTrees,
      (ε T = 1 ∨ ε T = -1) ∧ tr (treeProd sys S T) = (ε T : ℚ) * (2 : ℚ) ^ s := by
    intro T hT
    simpa [ε, hT] using Classical.choose_spec (hε_ex T hT)
  refine ⟨ε, fun T hT => (hε T hT).1, ?_⟩
  have hforest := forestSum_eq sys S
  have hbin : binSizes M = [M] := by
    change binSizes S.card = [S.card]
    rw [hScard]
    exact binSizes_pow_two_self (s - 1)
  have hdig : binaryDigitSum M = 1 := by
    rw [← binSizes_length M, hbin, List.length_singleton]
  have hmap_forest : (allForests S (binSizes M)).filter (IsGoodForest sys) =
      goodTrees.image (fun T => [(S, T)]) := by
    ext Φ
    simp only [Finset.mem_filter, Finset.mem_image, goodTrees]
    constructor
    · rintro ⟨hΦ, hGF⟩
      have hF : IsForest S (binSizes M) Φ :=
        (mem_allForests_iff (binSizes_pow_two M)).mp hΦ
      change IsForest S (binSizes S.card) Φ at hF
      rw [hbin] at hF
      cases hF with
      | cons _ A R _ _ T Φ' hDisj hU hAcard hT hΦ' =>
        cases hΦ'
        have hAS : A = S := by simpa using hU
        subst hAS
        refine ⟨T, ⟨(mem_allTrees_iff ⟨s - 1, hScard⟩).mpr hT, ?_⟩, rfl⟩
        exact hGF (A, T) List.mem_cons_self
    · rintro ⟨T, ⟨hT, hGT⟩, rfl⟩
      have hIsTree : IsTree S T := (mem_allTrees_iff ⟨s - 1, hScard⟩).mp hT
      refine ⟨(mem_allForests_iff (binSizes_pow_two M)).mpr ?_, ?_⟩
      · change IsForest S (binSizes S.card) [(S, T)]
        rw [hbin]
        exact IsForest.cons S S ∅ S.card [] T [] (Finset.disjoint_empty_right S)
          (Finset.union_empty S) rfl hIsTree IsForest.nil
      · simpa [IsGoodForest] using hGT
  have hforest_sum : ∑ Φ ∈ (allForests S (binSizes M)).filter (IsGoodForest sys),
      tr (forestProd sys Φ) = (∑ T ∈ goodTrees, (ε T : ℚ)) * (2 : ℚ) ^ s := by
    change ∑ Φ ∈ (allForests S (binSizes S.card)).filter (IsGoodForest sys),
      tr (forestProd sys Φ) = _
    rw [hmap_forest, Finset.sum_image]
    · calc
        ∑ T ∈ goodTrees, tr (forestProd sys [(S, T)])
          = ∑ T ∈ goodTrees, tr (treeProd sys S T) := by
            refine Finset.sum_congr rfl ?_
            intro T _
            simp [forestProd]
        _ = ∑ T ∈ goodTrees, (ε T : ℚ) * (2 : ℚ) ^ s := by
            refine Finset.sum_congr rfl ?_
            intro T hT
            exact (hε T hT).2
        _ = (∑ T ∈ goodTrees, (ε T : ℚ)) * (2 : ℚ) ^ s := by
            rw [← Finset.sum_mul]
    · intro T₁ _ T₂ _ h
      exact (Prod.ext_iff.mp (List.cons.inj h).1).2
  have htr_ord : ∑ w ∈ orderings S, tr (wordProd sys w) =
      (2 : ℚ) ^ (M - 1) * ((∑ T ∈ goodTrees, (ε T : ℚ)) * (2 : ℚ) ^ s) := by
    rw [← map_sum tr, hforest, map_nsmul, nsmul_eq_mul, map_sum, hforest_sum]
    have hpow : ((2 ^ (S.card - binaryDigitSum S.card) : ℕ) : ℚ) = (2 : ℚ) ^ (M - 1) := by
      have hsub : S.card - binaryDigitSum S.card = M - 1 := by rw [← hdig]
      rw [hsub]
      norm_cast
    rw [hpow]
  have h2M : (2 : ℚ) * M = (2 : ℚ) ^ s := by
    have hM : M = 2 ^ (s - 1) := hScard
    rw [hM]
    push_cast
    have hexp : s = (s - 1) + 1 := by omega
    conv_rhs => rw [hexp, pow_succ']
  have h2s_ne : (2 : ℚ) ^ s ≠ 0 := by positivity
  calc
    L_S = ((-1 : ℚ) ^ (M - 1) / (2 : ℚ) ^ s) *
        ((2 : ℚ) ^ (M - 1) * ((∑ T ∈ goodTrees, (ε T : ℚ)) * (2 : ℚ) ^ s)) := by
      simp only [L_S, htr_ord, h2M]
    _ = (-1 : ℚ) ^ (M - 1) * (2 : ℚ) ^ (M - 1) * ∑ T ∈ goodTrees, (ε T : ℚ) := by
      field_simp [h2s_ne]

/-- **Valuation of `L_{[M]}`**: If the number of good trees on `S` (of size `M = 2 ^ (s - 1)`)
is odd and `b_{[M]} = 0`, then `L_S ≠ 0` and `ν₂(L_S) = M - 1`. -/
theorem full_label_set_valuation (sys : SignedTransSystem α G K)
    (tr : G →+ ℚ) (s : ℕ) (hs : 1 ≤ s)
    (htr_one : tr 1 = (2 : ℚ) ^ s)
    (hzero : ∀ {X : G}, sys.isSignedTrans 0 X → X = 1 ∨ X = -1)
    (S : Finset α) (hScard : S.card = 2 ^ (s - 1)) (hclass : classSum sys S = 0)
    (hodd : Odd ((allTrees S).filter (IsGoodTree sys)).card) :
    let M := S.card
    let L_S : ℚ := ((-1 : ℚ) ^ (M - 1) / (2 * M)) *
      ∑ w ∈ orderings S, tr (wordProd sys w)
    L_S ≠ 0 ∧ padicValRat 2 L_S = (M - 1 : ℤ) := by
  intro M L_S
  obtain ⟨ε, hε_pm, hL_eq⟩ := full_label_set_formula sys tr s hs htr_one hzero S hScard hclass
  set goodTrees := (allTrees S).filter (IsGoodTree sys)
  set C : ℤ := ∑ T ∈ goodTrees, ε T
  have hC_odd : Odd C := by
    have hmod : ∀ T ∈ goodTrees, ε T % 2 = 1 := by
      intro T hT
      rcases hε_pm T hT with h1 | hm1
      · rw [h1]; norm_num
      · rw [hm1]; norm_num
    have hsum_mod : C % 2 = (goodTrees.card : ℤ) % 2 := by
      rw [show C = ∑ T ∈ goodTrees, ε T from rfl, Finset.sum_int_mod]
      have h1 : ∑ T ∈ goodTrees, ε T % 2 = ∑ _T ∈ goodTrees, (1 : ℤ) :=
        Finset.sum_congr rfl hmod
      rw [h1, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [Int.odd_iff, hsum_mod]
    have hnat : goodTrees.card % 2 = 1 := Nat.odd_iff.mp hodd
    omega
  have hC_ne : (C : ℚ) ≠ 0 := by
    intro h0
    have h0' : C = 0 := Int.cast_eq_zero.mp h0
    rw [h0'] at hC_odd
    exact absurd hC_odd (by decide)
  have hL_eq' : L_S = (-1 : ℚ) ^ (M - 1) * (2 : ℚ) ^ (M - 1) * (C : ℚ) := by
    simpa [C] using hL_eq
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hM_pos : 1 ≤ M := by
    rw [show M = S.card from rfl, hScard]
    exact Nat.one_le_pow _ 2 (by omega)
  refine ⟨?_, ?_⟩
  · rw [hL_eq']
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) (by positivity)) hC_ne
  · rw [hL_eq', padicValRat.mul (mul_ne_zero (pow_ne_zero _ (by norm_num)) (by positivity)) hC_ne,
      padicValRat.mul (pow_ne_zero _ (by norm_num)) (by positivity),
      padicValRat_neg_one_pow, padicValRat_two_pow, zero_add]
    have hC_val : padicValRat 2 (C : ℚ) = 0 := by
      rw [padicValRat.of_int]
      have hndiv : ¬ (2 : ℕ) ∣ C.natAbs := by
        intro hd
        have hd' : (2 : ℤ) ∣ C := Int.natCast_dvd.mpr hd
        obtain ⟨k, hk⟩ := hd'
        rw [hk] at hC_odd
        exact absurd hC_odd (by simp)
      simp [padicValInt, padicValNat.eq_zero_of_not_dvd hndiv]
    rw [hC_val, add_zero]
    omega

end Valuations


end Part3

namespace Part4


section PairLemmas

/-- A class in `V × V^*` over `𝔽₂ s`. -/
abbrev ClassVec (s : ℕ) := 𝔽₂ s × (𝔽₂ s →ₗ[ZMod 2] ZMod 2)

/-- The symmetric bilinear form `⟨(a, β), (c, γ)⟩ = β c + γ a` over `ZMod 2`. -/
def form {s : ℕ} (κ₁ κ₂ : ClassVec s) : ZMod 2 :=
  κ₁.2 κ₂.1 + κ₂.2 κ₁.1

@[local simp]
lemma form_self {s : ℕ} (κ : ClassVec s) : form κ κ = 0 := by
  simp [form, CharTwo.add_self_eq_zero]

lemma form_symm {s : ℕ} (κ₁ κ₂ : ClassVec s) : form κ₁ κ₂ = form κ₂ κ₁ := by
  simp [form, add_comm]

lemma form_add_left {s : ℕ} (κ₁ κ₂ κ₃ : ClassVec s) :
    form (κ₁ + κ₂) κ₃ = form κ₁ κ₃ + form κ₂ κ₃ := by
  simp only [form, Prod.fst_add, Prod.snd_add, LinearMap.add_apply, map_add]
  ring

lemma form_add_right {s : ℕ} (κ₁ κ₂ κ₃ : ClassVec s) :
    form κ₁ (κ₂ + κ₃) = form κ₁ κ₂ + form κ₁ κ₃ := by
  simp only [form, Prod.fst_add, Prod.snd_add, LinearMap.add_apply, map_add]
  ring

lemma form_pure_disp {s : ℕ} (δ a : 𝔽₂ s) (β : 𝔽₂ s →ₗ[ZMod 2] ZMod 2) :
    form (δ, 0) (a, β) = β δ := by
  simp [form]

/-- Setup for an even flag's adapted dual basis, height function, and label classes. -/
structure FlagData (s M : ℕ) where
  e_s : 𝔽₂ s
  s_last : Fin s
  eDual : Fin s → (𝔽₂ s →ₗ[ZMod 2] ZMod 2)
  d : Fin M → 𝔽₂ s
  h : Fin M → Fin s
  h_le_last : ∀ i, h i ≤ s_last
  h_eq : ∀ i, eDual (h i) (d i) = 1
  h_gt : ∀ i (m : Fin s), h i < m → eDual m (d i) = 0

/-- The class `b i = (e_s + d i, eDual s_last + eDual (h i))` of label `i`. -/
def FlagData.b {s M : ℕ} (F : FlagData s M) (i : Fin M) : ClassVec s :=
  (F.e_s + F.d i, F.eDual F.s_last + F.eDual (F.h i))

lemma lem_pair_vanish {s M : ℕ} (F : FlagData s M) {u v : Fin M} {j : Fin s}
    (hu : F.h u = j) (hv : F.h v = j) :
    ∀ m : Fin s, j ≤ m → F.eDual m (F.d u + F.d v) = 0 := by
  intro m hm
  rw [map_add]
  rcases eq_or_lt_of_le hm with rfl | hlt
  · rw [← hu, F.h_eq u, hu, ← hv, F.h_eq v, CharTwo.add_self_eq_zero]
  · rw [F.h_gt u m (hu ▸ hlt), F.h_gt v m (hv ▸ hlt), add_zero]

lemma lem_pair_sum {s M : ℕ} (F : FlagData s M) {u v : Fin M}
    (huv : F.h u = F.h v) :
    F.b u + F.b v = (F.d u + F.d v, 0) := by
  refine Prod.ext ?_ ?_
  · ext x
    simp only [FlagData.b, Prod.fst_add, Pi.add_apply]
    have h1 : F.e_s x + F.d u x + (F.e_s x + F.d v x) =
        (F.e_s x + F.e_s x) + (F.d u x + F.d v x) := by ring
    rw [h1, CharTwo.add_self_eq_zero, zero_add]
  · refine LinearMap.ext fun v' => ?_
    simp only [FlagData.b, Prod.snd_add, LinearMap.add_apply, LinearMap.zero_apply, huv]
    rw [add_add_add_comm, CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero, add_zero]

lemma lem_pair_form_ge {s M : ℕ} (F : FlagData s M) {u v i : Fin M} {j : Fin s}
    (hu : F.h u = j) (hv : F.h v = j) (hi : j ≤ F.h i) :
    form (F.b u + F.b v) (F.b i) = 0 := by
  rw [lem_pair_sum F (hu.trans hv.symm)]
  simp only [FlagData.b, form_pure_disp, LinearMap.add_apply]
  have h1 := lem_pair_vanish F hu hv F.s_last (hi.trans (F.h_le_last i))
  have h2 := lem_pair_vanish F hu hv (F.h i) hi
  rw [h1, h2, add_zero]

lemma lem_pair_form_eq {s M : ℕ} (F : FlagData s M) {u v i i' : Fin M}
    (huv : F.h u = F.h v) (hii' : F.h i = F.h i') :
    form (F.b u + F.b v) (F.b i + F.b i') = 0 := by
  rw [lem_pair_sum F huv, lem_pair_sum F hii', form_pure_disp, LinearMap.zero_apply]

lemma lem_pair_form_self {s M : ℕ} (F : FlagData s M) {u v : Fin M}
    (huv : F.h u = F.h v) :
    form (F.b u) (F.b v) = 0 := by
  have h1 : F.b v = F.b u + (F.b u + F.b v) := by
    refine Prod.ext ?_ ?_
    · ext x; simp only [Prod.fst_add, Pi.add_apply]
      rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
    · refine LinearMap.ext fun v' => ?_
      simp only [Prod.snd_add, LinearMap.add_apply]
      rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  rw [h1, form_add_right, form_self, zero_add, form_symm]
  exact lem_pair_form_ge F rfl huv.symm le_rfl

end PairLemmas

section Trees

variable {α : Type*} [DecidableEq α]

/-- Inductive node-set characterization of binary trees on `A : Finset α`. -/
inductive IsTree : Finset α → Finset (Finset α) → Prop
  | leaf (x : α) : IsTree {x} {{x}}
  | node {A A' A'' : Finset α} {T' T'' : Finset (Finset α)}
      (hdisj : Disjoint A' A'') (hunion : A' ∪ A'' = A) (hcard : A'.card = A''.card)
      (hT' : IsTree A' T') (hT'' : IsTree A'' T'') :
      IsTree A (insert A (T' ∪ T''))

lemma IsTree.root_mem {A : Finset α} {T : Finset (Finset α)} (hT : IsTree A T) :
    A ∈ T := by
  cases hT with
  | leaf x => exact Finset.mem_singleton_self ({x} : Finset α)
  | node _ _ _ _ _ => exact Finset.mem_insert_self _ _

lemma IsTree.subset_and_nonempty {A : Finset α} {T : Finset (Finset α)}
    (hT : IsTree A T) : ∀ C ∈ T, C ⊆ A ∧ C.Nonempty := by
  induction hT with
  | leaf x =>
    intro C hC
    rw [Finset.mem_singleton] at hC
    subst hC
    exact ⟨Finset.Subset.rfl, Finset.singleton_nonempty x⟩
  | node _ hunion _ hT' _ ih1 ih2 =>
    intro C hC
    rcases Finset.mem_insert.mp hC with rfl | hC
    · refine ⟨Finset.Subset.rfl, ?_⟩
      obtain ⟨hsub, hne⟩ := ih1 _ hT'.root_mem
      exact hne.mono (hunion ▸ Finset.subset_union_left)
    · rcases Finset.mem_union.mp hC with hC | hC
      · obtain ⟨hsub, hne⟩ := ih1 C hC
        exact ⟨hsub.trans (hunion ▸ Finset.subset_union_left), hne⟩
      · obtain ⟨hsub, hne⟩ := ih2 C hC
        exact ⟨hsub.trans (hunion ▸ Finset.subset_union_right), hne⟩

lemma IsTree.nonempty {A : Finset α} {T : Finset (Finset α)} (hT : IsTree A T) :
    A.Nonempty :=
  (hT.subset_and_nonempty A hT.root_mem).2

lemma IsTree.singleton_mem {A : Finset α} {T : Finset (Finset α)} (hT : IsTree A T) :
    ∀ x ∈ A, ({x} : Finset α) ∈ T := by
  induction hT with
  | leaf y =>
    intro x hx
    rw [Finset.mem_singleton] at hx
    subst hx
    exact Finset.mem_singleton_self ({x} : Finset α)
  | node _ hunion _ _ _ ih1 ih2 =>
    intro x hx
    rw [← hunion, Finset.mem_union] at hx
    apply Finset.mem_insert_of_mem
    rcases hx with hx | hx
    · exact Finset.mem_union_left _ (ih1 x hx)
    · exact Finset.mem_union_right _ (ih2 x hx)

lemma IsTree.laminar {A : Finset α} {T : Finset (Finset α)} (hT : IsTree A T) :
    ∀ X ∈ T, ∀ Y ∈ T, X ⊆ Y ∨ Y ⊆ X ∨ Disjoint X Y := by
  induction hT with
  | leaf x =>
    intro X hX Y hY
    rw [Finset.mem_singleton] at hX hY
    subst hX hY
    exact Or.inl Finset.Subset.rfl
  | node hdisj hunion _ hT' hT'' ih1 ih2 =>
    intro X hX Y hY
    rcases Finset.mem_insert.mp hX with rfl | hX'
    · refine Or.inr (Or.inl ?_)
      rcases Finset.mem_insert.mp hY with rfl | hY'
      · exact Finset.Subset.rfl
      · rcases Finset.mem_union.mp hY' with hY'' | hY''
        · exact (hT'.subset_and_nonempty Y hY'').1.trans (hunion ▸ Finset.subset_union_left)
        · exact (hT''.subset_and_nonempty Y hY'').1.trans (hunion ▸ Finset.subset_union_right)
    · rcases Finset.mem_insert.mp hY with rfl | hY'
      · refine Or.inl ?_
        rcases Finset.mem_union.mp hX' with hX'' | hX''
        · exact (hT'.subset_and_nonempty X hX'').1.trans (hunion ▸ Finset.subset_union_left)
        · exact (hT''.subset_and_nonempty X hX'').1.trans (hunion ▸ Finset.subset_union_right)
      · rcases Finset.mem_union.mp hX' with hX'' | hX'' <;>
            rcases Finset.mem_union.mp hY' with hY'' | hY''
        · exact ih1 X hX'' Y hY''
        · exact Or.inr (Or.inr (hdisj.mono (hT'.subset_and_nonempty X hX'').1
            (hT''.subset_and_nonempty Y hY'').1))
        · exact Or.inr (Or.inr (hdisj.symm.mono (hT''.subset_and_nonempty X hX'').1
            (hT'.subset_and_nonempty Y hY'').1))
        · exact ih2 X hX'' Y hY''

lemma IsTree.cherry_of_mem {A : Finset α} {T : Finset (Finset α)} (hT : IsTree A T)
    (hcard : 2 ≤ A.card) : ∀ x ∈ A, ∃ y ∈ A, y ≠ x ∧ ({x, y} : Finset α) ∈ T := by
  induction hT with
  | leaf x => simp at hcard
  | node hdisj hunion hce hT' hT'' ih1 ih2 =>
    rename_i A A' A'' T' T''
    intro x hx
    have hpos : 0 < A'.card := hT'.nonempty.card_pos
    rcases Nat.lt_or_ge A'.card 2 with hlt | hge
    · have hc1 : A'.card = 1 := by omega
      have hc2 : A''.card = 1 := by omega
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hc1
      obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hc2
      have hab : a ≠ b := by
        intro heq
        subst heq
        exact Finset.disjoint_left.mp hdisj (ha ▸ Finset.mem_singleton_self a)
          (hb ▸ Finset.mem_singleton_self a)
      have hA : A = ({a, b} : Finset α) := by
        rw [← hunion, ha, hb]; ext z; simp
      rw [← hunion, ha, hb, Finset.mem_union] at hx
      rcases hx with hx | hx
      · rw [Finset.mem_singleton] at hx; subst hx
        refine ⟨b, ?_, hab.symm, ?_⟩
        · rw [hA]; simp
        · rw [← hA]; exact Finset.mem_insert_self _ _
      · rw [Finset.mem_singleton] at hx; subst hx
        refine ⟨a, ?_, hab, ?_⟩
        · rw [hA]; simp
        · rw [Finset.pair_comm, ← hA]; exact Finset.mem_insert_self _ _
    · have hge2 : 2 ≤ A''.card := hce ▸ hge
      rw [← hunion, Finset.mem_union] at hx
      rcases hx with hx | hx
      · obtain ⟨y, hyA, hyx, hyT⟩ := ih1 hge x hx
        exact ⟨y, hunion ▸ Finset.mem_union_left _ hyA, hyx,
          Finset.mem_insert_of_mem (Finset.mem_union_left _ hyT)⟩
      · obtain ⟨y, hyA, hyx, hyT⟩ := ih2 hge2 x hx
        exact ⟨y, hunion ▸ Finset.mem_union_right _ hyA, hyx,
          Finset.mem_insert_of_mem (Finset.mem_union_right _ hyT)⟩

lemma IsTree.map_equiv {A : Finset α} {T : Finset (Finset α)} (hT : IsTree A T) (e : α ≃ α) :
    IsTree (A.image e) (T.image (Finset.image e)) := by
  induction hT with
  | leaf x =>
    simpa [Finset.image_singleton] using IsTree.leaf (e x)
  | node hdisj hunion hce hT' hT'' ih1 ih2 =>
    rename_i A A' A'' T' T''
    have hdisj' : Disjoint (A'.image e) (A''.image e) := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz1
      obtain ⟨y, hy, heq⟩ := Finset.mem_image.mp hz2
      exact Finset.disjoint_left.mp hdisj hx (e.injective heq ▸ hy)
    have hunion' : A'.image e ∪ A''.image e = A.image e := by
      rw [← Finset.image_union, hunion]
    have hcard' : (A'.image e).card = (A''.image e).card := by
      rw [Finset.card_image_of_injective _ e.injective,
        Finset.card_image_of_injective _ e.injective, hce]
    simpa [Finset.image_insert, Finset.image_union] using
      IsTree.node hdisj' hunion' hcard' ih1 ih2

/-- Transposition of `u` and `v` on a tree `T`: applies `Equiv.swap u v` to every node. -/
def swapTree (u v : α) (T : Finset (Finset α)) : Finset (Finset α) :=
  T.image (Finset.image (Equiv.swap u v))

lemma swapTree_involutive (u v : α) (T : Finset (Finset α)) :
    swapTree u v (swapTree u v T) = T := by
  ext C
  simp only [swapTree, Finset.mem_image]
  constructor
  · rintro ⟨D, ⟨E, hE, rfl⟩, rfl⟩
    have heq : (E.image (Equiv.swap u v)).image (Equiv.swap u v) = E := by
      ext x; simp [Finset.mem_image]
    rwa [heq]
  · intro hC
    refine ⟨C.image (Equiv.swap u v), ⟨C, hC, rfl⟩, ?_⟩
    ext x; simp [Finset.mem_image]

lemma swapTree_isTree {A : Finset α} {T : Finset (Finset α)} (hT : IsTree A T)
    {u v : α} (hu : u ∈ A) (hv : v ∈ A) :
    IsTree A (swapTree u v T) := by
  have him : A.image (Equiv.swap u v) = A := by
    ext x
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rcases eq_or_ne y u with rfl | hyu
      · simpa using hv
      · rcases eq_or_ne y v with rfl | hyv
        · simpa using hu
        · simpa [Equiv.swap_apply_of_ne_of_ne hyu hyv] using hy
    · intro hx
      refine ⟨Equiv.swap u v x, ?_, Equiv.swap_apply_self u v x⟩
      rcases eq_or_ne x u with rfl | hxu
      · simpa using hv
      · rcases eq_or_ne x v with rfl | hxv
        · simpa using hu
        · simpa [Equiv.swap_apply_of_ne_of_ne hxu hxv] using hx
  rw [← him]
  exact hT.map_equiv (Equiv.swap u v)

/-- `lem:transposition`: for `u ≠ v` in `A`, `swapTree u v T = T ↔ {u, v} ∈ T`. -/
lemma lem_transposition {A : Finset α} {T : Finset (Finset α)} (hT : IsTree A T)
    {u v : α} (hu : u ∈ A) (hv : v ∈ A) (huv : u ≠ v) :
    swapTree u v T = T ↔ ({u, v} : Finset α) ∈ T := by
  constructor
  · intro hswap
    by_contra hnot
    have hcard2 : 2 ≤ A.card := Finset.one_lt_card.mpr ⟨u, hu, v, hv, huv⟩
    obtain ⟨i, _, hiu, hiT⟩ := hT.cherry_of_mem hcard2 u hu
    have hiv : i ≠ v := by
      intro heq; subst heq; exact hnot hiT
    have hmem_swap : ({v, i} : Finset α) ∈ swapTree u v T := by
      refine Finset.mem_image.mpr ⟨{u, i}, hiT, ?_⟩
      ext x
      simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨y, hy_mem, hy_eq⟩
        rcases hy_mem with rfl | rfl
        · exact Or.inl (by rw [← hy_eq, Equiv.swap_apply_left])
        · exact Or.inr (by rw [← hy_eq, Equiv.swap_apply_of_ne_of_ne hiu hiv])
      · rintro (hx_eq | hx_eq)
        · exact ⟨u, Or.inl rfl, by rw [hx_eq, Equiv.swap_apply_left]⟩
        · exact ⟨i, Or.inr rfl, by rw [hx_eq, Equiv.swap_apply_of_ne_of_ne hiu hiv]⟩
    rw [hswap] at hmem_swap
    rcases hT.laminar {u, i} hiT {v, i} hmem_swap with hsub | hsub | hdisj
    · have h1 : ({u, i} : Finset α).card = 2 := Finset.card_pair hiu.symm
      have h2 : ({v, i} : Finset α).card = 2 := Finset.card_pair hiv.symm
      have heq : ({u, i} : Finset α) = {v, i} := Finset.eq_of_subset_of_card_le hsub (by omega)
      have hu_mem : u ∈ ({v, i} : Finset α) := heq ▸ Finset.mem_insert_self u {i}
      simp [huv, hiu.symm] at hu_mem
    · have h1 : ({u, i} : Finset α).card = 2 := Finset.card_pair hiu.symm
      have h2 : ({v, i} : Finset α).card = 2 := Finset.card_pair hiv.symm
      have heq : ({v, i} : Finset α) = {u, i} := Finset.eq_of_subset_of_card_le hsub (by omega)
      have hv_mem : v ∈ ({u, i} : Finset α) := heq ▸ Finset.mem_insert_self v {i}
      simp [huv.symm, hiv.symm] at hv_mem
    · exact Finset.disjoint_right.mp hdisj (Finset.mem_insert_of_mem (Finset.mem_singleton_self i))
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self i))
  · intro huvT
    have hsub : swapTree u v T ⊆ T := by
      intro D hD
      obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hD
      by_cases hCu : C = {u}
      · subst hCu
        simpa [Finset.image_singleton] using hT.singleton_mem v hv
      by_cases hCv : C = {v}
      · subst hCv
        simpa [Finset.image_singleton] using hT.singleton_mem u hu
      have hfix : C.image (Equiv.swap u v) = C := by
        rcases hT.laminar C hC {u, v} huvT with hsub1 | hsub2 | hdisj
        · have hCne := (hT.subset_and_nonempty C hC).2
          have : C = {u, v} := by
            ext x
            constructor
            · exact fun hx => hsub1 hx
            · intro hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl
              · by_contra hnu
                apply hCv
                ext y
                simp only [Finset.mem_singleton]
                exact ⟨fun hy => by
                  have := hsub1 hy
                  simp only [Finset.mem_insert, Finset.mem_singleton] at this
                  exact this.resolve_left (fun h => hnu (h ▸ hy)),
                  fun hy => hy ▸ (hCne.elim fun z hz => by
                    have := hsub1 hz
                    simp only [Finset.mem_insert, Finset.mem_singleton] at this
                    rcases this with rfl | rfl
                    · exact absurd hz hnu
                    · exact hz)⟩
              · by_contra hnv
                apply hCu
                ext y
                simp only [Finset.mem_singleton]
                exact ⟨fun hy => by
                  have := hsub1 hy
                  simp only [Finset.mem_insert, Finset.mem_singleton] at this
                  exact this.resolve_right (fun h => hnv (h ▸ hy)),
                  fun hy => hy ▸ (hCne.elim fun z hz => by
                    have := hsub1 hz
                    simp only [Finset.mem_insert, Finset.mem_singleton] at this
                    rcases this with rfl | rfl
                    · exact hz
                    · exact absurd hz hnv)⟩
          subst this
          ext x; simp [or_comm]
        · ext x
          simp only [Finset.mem_image]
          constructor
          · rintro ⟨y, hy, rfl⟩
            rcases eq_or_ne y u with rfl | hyu
            · exact hsub2 (by simp)
            · rcases eq_or_ne y v with rfl | hyv
              · exact hsub2 (by simp)
              · simpa [Equiv.swap_apply_of_ne_of_ne hyu hyv] using hy
          · intro hx
            refine ⟨Equiv.swap u v x, ?_, Equiv.swap_apply_self u v x⟩
            rcases eq_or_ne x u with rfl | hxu
            · exact hsub2 (by simp)
            · rcases eq_or_ne x v with rfl | hxv
              · exact hsub2 (by simp)
              · simpa [Equiv.swap_apply_of_ne_of_ne hxu hxv] using hx
        · ext x
          simp only [Finset.mem_image]
          have hnu : u ∉ C := Finset.disjoint_right.mp hdisj (Finset.mem_insert_self u {v})
          have hnv : v ∉ C :=
            Finset.disjoint_right.mp hdisj (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
          constructor
          · rintro ⟨y, hy, rfl⟩
            have hyu : y ≠ u := fun h => hnu (h ▸ hy)
            have hyv : y ≠ v := fun h => hnv (h ▸ hy)
            simpa [Equiv.swap_apply_of_ne_of_ne hyu hyv] using hy
          · intro hx
            have hxu : x ≠ u := fun h => hnu (h ▸ hx)
            have hxv : x ≠ v := fun h => hnv (h ▸ hx)
            exact ⟨x, hx, Equiv.swap_apply_of_ne_of_ne hxu hxv⟩
      rw [hfix]
      exact hC
    have hcard_eq : (swapTree u v T).card = T.card := by
      apply Finset.card_image_of_injective T
      intro C₁ C₂ h
      exact Finset.image_injective (Equiv.swap u v).injective h
    exact Finset.eq_of_subset_of_card_le hsub hcard_eq.ge

end Trees

section StepAndParity

/-- Sum of label classes over a subset `S : Finset (Fin M)`. -/
def bSum {s M : ℕ} (F : FlagData s M) (S : Finset (Fin M)) : ClassVec s :=
  ∑ x ∈ S, F.b x

lemma form_sum_right {s M : ℕ} (κ : ClassVec s) (S : Finset (Fin M))
    (g : Fin M → ClassVec s) :
    form κ (∑ x ∈ S, g x) = ∑ x ∈ S, form κ (g x) := by
  induction S using Finset.induction with
  | empty => simp [form]
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, form_add_right, ih]

/-- A tree `T` on `Fin M` is good if `form (bSum F C') (bSum F C'') = 0` for every node's
children `C'`, `C''`. -/
def IsGood {s M : ℕ} (F : FlagData s M) (T : Finset (Finset (Fin M))) : Prop :=
  ∀ C ∈ T, ∀ C' ∈ T, ∀ C'' ∈ T,
    C' ∪ C'' = C → Disjoint C' C'' → C'.card = C''.card →
    form (bSum F C') (bSum F C'') = 0

/-- Partition of `Fin M` into `m` equal-height pairs ordered by nondecreasing height. -/
structure HeightPartition {s M : ℕ} (F : FlagData s M) (m : ℕ) where
  P : Fin m → Finset (Fin M)
  card_eq : ∀ r, (P r).card = 2
  disj : Pairwise (fun r₁ r₂ => Disjoint (P r₁) (P r₂))
  cover : ∀ x : Fin M, ∃ r, x ∈ P r
  same_height : ∀ r, ∀ x ∈ P r, ∀ y ∈ P r, F.h x = F.h y
  mono_height : ∀ r₁ r₂, r₁ ≤ r₂ → ∀ x ∈ P r₁, ∀ y ∈ P r₂, F.h x ≤ F.h y

lemma HeightPartition.pair_elems {s M m : ℕ} {F : FlagData s M}
    (HP : HeightPartition F m) (r : Fin m) :
    ∃ u v : Fin M, u ≠ v ∧ HP.P r = {u, v} := by
  obtain ⟨u, v, huv, hP⟩ := Finset.card_eq_two.mp (HP.card_eq r)
  exact ⟨u, v, huv, hP⟩

/-- The set of good trees on `Fin M` in which `P 0, ..., P (ℓ - 1)` are all nodes (cherries). -/
def G {s M m : ℕ} (F : FlagData s M) (HP : HeightPartition F m) (ℓ : ℕ) :=
  {T : Finset (Finset (Fin M)) //
    IsTree Finset.univ T ∧ IsGood F T ∧ ∀ r : Fin m, r.1 < ℓ → HP.P r ∈ T}

noncomputable scoped instance {s M m : ℕ} (F : FlagData s M)
    (HP : HeightPartition F m) (ℓ : ℕ) :
    Fintype (G F HP ℓ) := by
  unfold G
  exact Fintype.ofFinite _

lemma bSum_swap_eq {s M : ℕ} (F : FlagData s M) {u v : Fin M} (huv : u ≠ v)
    (C : Finset (Fin M)) :
    bSum F (C.image (Equiv.swap u v)) =
      bSum F C + if (u ∈ C) ≠ (v ∈ C) then F.b u + F.b v else 0 := by
  by_cases hu : u ∈ C <;> by_cases hv : v ∈ C
  · have him : C.image (Equiv.swap u v) = C := by
      ext x; simp only [Finset.mem_image]
      constructor
      · rintro ⟨y, hy, rfl⟩
        rcases eq_or_ne y u with rfl | hyu
        · simpa using hv
        · rcases eq_or_ne y v with rfl | hyv
          · simpa using hu
          · simpa [Equiv.swap_apply_of_ne_of_ne hyu hyv] using hy
      · intro hx
        refine ⟨Equiv.swap u v x, ?_, Equiv.swap_apply_self u v x⟩
        rcases eq_or_ne x u with rfl | hxu
        · simpa using hv
        · rcases eq_or_ne x v with rfl | hxv
          · simpa using hu
          · simpa [Equiv.swap_apply_of_ne_of_ne hxu hxv] using hx
    simp [him, hu, hv]
  · have hne : (u ∈ C) ≠ (v ∈ C) := by simp [hu, hv]
    simp only [if_pos hne, bSum]
    have heq : C.image (Equiv.swap u v) = insert v (C.erase u) := by
      ext x; simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨y, hy, rfl⟩
        rcases eq_or_ne y u with hy_eq | hyu
        · exact Or.inl (by rw [hy_eq, Equiv.swap_apply_left])
        · have hyv : y ≠ v := fun h => hv (h ▸ hy)
          exact Or.inr ⟨by rw [Equiv.swap_apply_of_ne_of_ne hyu hyv]; exact hyu,
            by rw [Equiv.swap_apply_of_ne_of_ne hyu hyv]; exact hy⟩
      · rintro (hx_eq | ⟨hxu, hxC⟩)
        · exact ⟨u, hu, by rw [hx_eq, Equiv.swap_apply_left]⟩
        · have hxv : x ≠ v := fun h => hv (h ▸ hxC)
          exact ⟨x, hxC, Equiv.swap_apply_of_ne_of_ne hxu hxv⟩
    rw [heq, Finset.sum_insert (fun h => hv (Finset.mem_erase.mp h).2)]
    have hsplit := Finset.add_sum_erase C F.b hu
    rw [← hsplit]
    have h2 : F.b u + F.b u = 0 := by ext i <;> simp [CharTwo.add_self_eq_zero]
    calc F.b v + ∑ x ∈ C.erase u, F.b x
        = 0 + (F.b v + ∑ x ∈ C.erase u, F.b x) := (zero_add _).symm
      _ = (F.b u + F.b u) + (F.b v + ∑ x ∈ C.erase u, F.b x) := by rw [h2]
      _ = F.b u + ∑ x ∈ C.erase u, F.b x + (F.b u + F.b v) := by abel
  · have hne : (u ∈ C) ≠ (v ∈ C) := by simp [hu, hv]
    simp only [if_pos hne, bSum]
    have heq : C.image (Equiv.swap u v) = insert u (C.erase v) := by
      ext x; simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨y, hy, rfl⟩
        rcases eq_or_ne y v with hy_eq | hyv
        · exact Or.inl (by rw [hy_eq, Equiv.swap_apply_right])
        · have hyu : y ≠ u := fun h => hu (h ▸ hy)
          exact Or.inr ⟨by rw [Equiv.swap_apply_of_ne_of_ne hyu hyv]; exact hyv,
            by rw [Equiv.swap_apply_of_ne_of_ne hyu hyv]; exact hy⟩
      · rintro (hx_eq | ⟨hxv, hxC⟩)
        · exact ⟨v, hv, by rw [hx_eq, Equiv.swap_apply_right]⟩
        · have hxu : x ≠ u := fun h => hu (h ▸ hxC)
          exact ⟨x, hxC, Equiv.swap_apply_of_ne_of_ne hxu hxv⟩
    rw [heq, Finset.sum_insert (fun h => hu (Finset.mem_erase.mp h).2)]
    have hsplit := Finset.add_sum_erase C F.b hv
    rw [← hsplit]
    have h2 : F.b v + F.b v = 0 := by ext i <;> simp [CharTwo.add_self_eq_zero]
    calc F.b u + ∑ x ∈ C.erase v, F.b x
        = 0 + (F.b u + ∑ x ∈ C.erase v, F.b x) := (zero_add _).symm
      _ = (F.b v + F.b v) + (F.b u + ∑ x ∈ C.erase v, F.b x) := by rw [h2]
      _ = F.b v + ∑ x ∈ C.erase v, F.b x + (F.b u + F.b v) := by abel
  · have him : C.image (Equiv.swap u v) = C := by
      ext x; simp only [Finset.mem_image]
      constructor
      · rintro ⟨y, hy, rfl⟩
        have hyu : y ≠ u := fun h => hu (h ▸ hy)
        have hyv : y ≠ v := fun h => hv (h ▸ hy)
        simpa [Equiv.swap_apply_of_ne_of_ne hyu hyv] using hy
      · intro hx
        have hxu : x ≠ u := fun h => hu (h ▸ hx)
        have hxv : x ≠ v := fun h => hv (h ▸ hx)
        exact ⟨x, hx, Equiv.swap_apply_of_ne_of_ne hxu hxv⟩
    simp [him, hu, hv]

lemma lem_step_claim {s M m : ℕ} (F : FlagData s M) (HP : HeightPartition F m)
    {ℓ : Fin m} {u v : Fin M} (hP : HP.P ℓ = {u, v})
    {T : Finset (Finset (Fin M))} (hT : IsTree Finset.univ T)
    (hprev : ∀ r : Fin m, r < ℓ → HP.P r ∈ T) :
    ∀ C ∈ T, (2 ≤ C.card ∨ ∃ x, C = {x} ∧ F.h u ≤ F.h x) →
      form (F.b u + F.b v) (bSum F C) = 0 := by
  have huP : u ∈ HP.P ℓ := hP ▸ Finset.mem_insert_self u {v}
  have hvP : v ∈ HP.P ℓ := hP ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
  have huv_h : F.h u = F.h v := HP.same_height ℓ u huP v hvP
  intro C hC hcond
  rcases hcond with hcard2 | ⟨x, rfl, hx⟩
  · have hsplit : C = C.filter (fun x => F.h x < F.h u) ∪
        C.filter (fun x => F.h u ≤ F.h x) := by
      ext x; simp only [Finset.mem_union, Finset.mem_filter]
      have := lt_or_ge (F.h x) (F.h u); tauto
    have hdisj : Disjoint (C.filter (fun x => F.h x < F.h u))
        (C.filter (fun x => F.h u ≤ F.h x)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_filter] at hx1 hx2
      exact absurd hx1.2 (not_lt.mpr hx2.2)
    rw [bSum, hsplit, Finset.sum_union hdisj, form_add_right]
    have hhigh : form (F.b u + F.b v)
        (∑ x ∈ C.filter (fun x => F.h u ≤ F.h x), F.b x) = 0 := by
      rw [form_sum_right]
      apply Finset.sum_eq_zero
      intro x hx
      rw [Finset.mem_filter] at hx
      exact lem_pair_form_ge F rfl huv_h.symm hx.2
    rw [hhigh, add_zero]
    let R := Finset.univ.filter (fun r : Fin m => HP.P r ⊆ C.filter (fun x => F.h x < F.h u))
    have hlow_eq : C.filter (fun x => F.h x < F.h u) = R.biUnion HP.P := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, R]
      constructor
      · intro hx
        obtain ⟨hxC, hxu⟩ := hx
        obtain ⟨r, hxr⟩ := HP.cover x
        refine ⟨r, ?_, hxr⟩
        have hrℓ : r < ℓ := by
          by_contra hge
          rw [not_lt] at hge
          exact absurd (HP.mono_height ℓ r hge u huP x hxr) (not_le_of_gt hxu)
        have hrT : HP.P r ∈ T := hprev r hrℓ
        have hPr_sub_C : HP.P r ⊆ C := by
          rcases hT.laminar (HP.P r) hrT C hC with h1 | h2 | h3
          · exact h1
          · have hc := HP.card_eq r
            exact (Finset.eq_of_subset_of_card_le h2 (by omega)) ▸ Finset.Subset.rfl
          · exact absurd hxr (Finset.disjoint_right.mp h3 hxC)
        intro y hy
        rw [Finset.mem_filter]
        exact ⟨hPr_sub_C hy, (HP.same_height r y hy x hxr).symm ▸ hxu⟩
      · rintro ⟨r, hsub, hxr⟩
        exact Finset.mem_filter.mp (hsub hxr)
    rw [hlow_eq, Finset.sum_biUnion (fun r₁ _ r₂ _ hne => HP.disj hne), form_sum_right]
    apply Finset.sum_eq_zero
    intro r _
    obtain ⟨a, b, hab, hPr⟩ := HP.pair_elems r
    rw [hPr, Finset.sum_pair hab, lem_pair_form_eq F huv_h
      (HP.same_height r a (hPr ▸ Finset.mem_insert_self a {b})
        b (hPr ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)))]
  · simp only [bSum, Finset.sum_singleton]
    exact lem_pair_form_ge F rfl huv_h.symm hx

lemma swapTree_good {s M m : ℕ} (F : FlagData s M) (HP : HeightPartition F m)
    {ℓ : Fin m} {u v : Fin M} (huv : u ≠ v) (hP : HP.P ℓ = {u, v})
    {T : Finset (Finset (Fin M))} (hT : IsTree Finset.univ T) (hgood : IsGood F T)
    (hprev : ∀ r : Fin m, r < ℓ → HP.P r ∈ T) :
    IsGood F (swapTree u v T) := by
  have huP : u ∈ HP.P ℓ := hP ▸ Finset.mem_insert_self u {v}
  have hvP : v ∈ HP.P ℓ := hP ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
  have huv_h : F.h u = F.h v := HP.same_height ℓ u huP v hvP
  intro D hD D' hD' D'' hD'' hunion hdisj hcard
  obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hD
  obtain ⟨C', hC', rfl⟩ := Finset.mem_image.mp hD'
  obtain ⟨C'', hC'', rfl⟩ := Finset.mem_image.mp hD''
  have hinj : Function.Injective (Equiv.swap u v) := (Equiv.swap u v).injective
  have hunionC : C' ∪ C'' = C := by
    apply Finset.image_injective hinj
    rw [Finset.image_union, hunion]
  have hdisjC : Disjoint C' C'' := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact Finset.disjoint_left.mp hdisj
      (Finset.mem_image_of_mem _ hx1) (Finset.mem_image_of_mem _ hx2)
  have hcardC : C'.card = C''.card := by
    rw [← Finset.card_image_of_injective C' hinj,
      ← Finset.card_image_of_injective C'' hinj, hcard]
  rw [bSum_swap_eq F huv C', bSum_swap_eq F huv C'']
  rw [form_add_left, form_add_right, form_add_right]
  have h0 : form (bSum F C') (bSum F C'') = 0 := hgood C hC C' hC' C'' hC'' hunionC hdisjC hcardC
  rw [h0, zero_add]
  have h1 : form (bSum F C') (if (u ∈ C'') ≠ (v ∈ C'') then F.b u + F.b v else 0) = 0 := by
    split_ifs with hc
    · rw [form_symm]
      apply lem_step_claim F HP hP hT hprev C' hC'
      rcases Nat.lt_or_ge C'.card 2 with hlt | hge
      · refine Or.inr ?_
        have hC'ne : C'.Nonempty := (hT.subset_and_nonempty C' hC').2
        have hC'1 : C'.card = 1 := by have := hC'ne.card_pos; omega
        have hC''1 : C''.card = 1 := hcardC ▸ hC'1
        obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hC'1
        refine ⟨x, hx, ?_⟩
        by_contra hlt_h
        rw [not_le] at hlt_h
        obtain ⟨r, hxr⟩ := HP.cover x
        have hrℓ : r < ℓ := by
          by_contra hge_r
          rw [not_lt] at hge_r
          exact absurd (HP.mono_height ℓ r hge_r u huP x hxr) (not_le_of_gt hlt_h)
        have hrT : HP.P r ∈ T := hprev r hrℓ
        have hC2 : C.card = 2 := by
          rw [← hunionC, Finset.card_union_of_disjoint hdisjC, hC'1, hC''1]
        have hxC : x ∈ C :=
          hunionC ▸ Finset.mem_union_left _ (hx ▸ Finset.mem_singleton_self x)
        have hC_eq_Pr : C = HP.P r := by
          rcases hT.laminar C hC (HP.P r) hrT with hsub1 | hsub2 | hdisj_r
          · exact Finset.eq_of_subset_of_card_le hsub1 (by rw [HP.card_eq r, hC2])
          · exact (Finset.eq_of_subset_of_card_le hsub2 (by rw [HP.card_eq r, hC2])).symm
          · exact absurd hxC (Finset.disjoint_right.mp hdisj_r hxr)
        have hdisj_rℓ : Disjoint (HP.P r) (HP.P ℓ) := HP.disj (ne_of_lt hrℓ)
        have hC''_sub : C'' ⊆ HP.P r := by
          rw [← hC_eq_Pr, ← hunionC]
          exact Finset.subset_union_right
        have hu_not : u ∉ C'' := fun huC'' =>
          Finset.disjoint_left.mp hdisj_rℓ (hC''_sub huC'') huP
        have hv_not : v ∉ C'' := fun hvC'' =>
          Finset.disjoint_left.mp hdisj_rℓ (hC''_sub hvC'') hvP
        exact hc (by simp [hu_not, hv_not])
      · exact Or.inl hge
    · simp [form]
  have h2 : form (if (u ∈ C') ≠ (v ∈ C') then F.b u + F.b v else 0) (bSum F C'') = 0 := by
    split_ifs with hc
    · apply lem_step_claim F HP hP hT hprev C'' hC''
      rcases Nat.lt_or_ge C''.card 2 with hlt | hge
      · refine Or.inr ?_
        have hC''ne : C''.Nonempty := (hT.subset_and_nonempty C'' hC'').2
        have hC''1 : C''.card = 1 := by have := hC''ne.card_pos; omega
        have hC'1 : C'.card = 1 := hcardC.symm ▸ hC''1
        obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hC''1
        refine ⟨x, hx, ?_⟩
        by_contra hlt_h
        rw [not_le] at hlt_h
        obtain ⟨r, hxr⟩ := HP.cover x
        have hrℓ : r < ℓ := by
          by_contra hge_r
          rw [not_lt] at hge_r
          exact absurd (HP.mono_height ℓ r hge_r u huP x hxr) (not_le_of_gt hlt_h)
        have hrT : HP.P r ∈ T := hprev r hrℓ
        have hC2 : C.card = 2 := by
          rw [← hunionC, Finset.card_union_of_disjoint hdisjC, hC'1, hC''1]
        have hxC : x ∈ C :=
          hunionC ▸ Finset.mem_union_right _ (hx ▸ Finset.mem_singleton_self x)
        have hC_eq_Pr : C = HP.P r := by
          rcases hT.laminar C hC (HP.P r) hrT with hsub1 | hsub2 | hdisj_r
          · exact Finset.eq_of_subset_of_card_le hsub1 (by rw [HP.card_eq r, hC2])
          · exact (Finset.eq_of_subset_of_card_le hsub2 (by rw [HP.card_eq r, hC2])).symm
          · exact absurd hxC (Finset.disjoint_right.mp hdisj_r hxr)
        have hdisj_rℓ : Disjoint (HP.P r) (HP.P ℓ) := HP.disj (ne_of_lt hrℓ)
        have hC'_sub : C' ⊆ HP.P r := by
          rw [← hC_eq_Pr, ← hunionC]
          exact Finset.subset_union_left
        have hu_not : u ∉ C' := fun huC' =>
          Finset.disjoint_left.mp hdisj_rℓ (hC'_sub huC') huP
        have hv_not : v ∉ C' := fun hvC' =>
          Finset.disjoint_left.mp hdisj_rℓ (hC'_sub hvC') hvP
        exact hc (by simp [hu_not, hv_not])
      · exact Or.inl hge
    · simp [form]
  have h3 : form (if (u ∈ C') ≠ (v ∈ C') then F.b u + F.b v else 0)
      (if (u ∈ C'') ≠ (v ∈ C'') then F.b u + F.b v else 0) = 0 := by
    split_ifs
    · exact form_self _
    · simp [form]
    · simp [form]
    · simp [form]
  rw [h1, h2, h3, add_zero, add_zero]

lemma involution_card_mod_two {α : Type*} [Fintype α] [DecidableEq α]
    (f : α → α) (hf : ∀ x, f (f x) = x) :
    Fintype.card α ≡ Fintype.card {x : α // f x = x} [MOD 2] := by
  have hmain : ∀ S : Finset α, (∀ x ∈ S, f x ∈ S) →
      S.card ≡ (S.filter (fun x => f x = x)).card [MOD 2] := by
    intro S
    induction S using Finset.strongInduction with
    | H S ih =>
      intro hclosed
      by_cases hfix : ∀ x ∈ S, f x = x
      · have heq : S.filter (fun x => f x = x) = S := Finset.filter_true_of_mem hfix
        rw [heq]
      · push Not at hfix
        obtain ⟨x, hxS, hfx⟩ := hfix
        have hfxS : f x ∈ S := hclosed x hxS
        let S' := (S.erase x).erase (f x)
        have hS'_sub : S' ⊂ S := by
          rw [Finset.ssubset_iff_of_subset
            ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))]
          exact ⟨x, hxS, fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl⟩
        have hS'_closed : ∀ y ∈ S', f y ∈ S' := by
          intro y hy
          have hy' := Finset.mem_erase.mp hy
          have hy'' := Finset.mem_erase.mp hy'.2
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hclosed y hy''.2⟩⟩
          · intro hfy
            apply hy''.1
            rw [← hf y, hfy, hf x]
          · intro hfy
            apply hy'.1
            rw [← hf y, hfy]
        have ih' := ih S' hS'_sub hS'_closed
        have hcard_S : S.card = S'.card + 2 := by
          have hfx_mem : f x ∈ S.erase x := Finset.mem_erase.mpr ⟨hfx, hfxS⟩
          have h1 := Finset.card_erase_add_one hxS
          have h2 := Finset.card_erase_add_one hfx_mem
          change S'.card + 1 = (S.erase x).card at h2
          omega
        have hfilt_eq : S'.filter (fun y => f y = y) = S.filter (fun y => f y = y) := by
          ext y
          simp only [Finset.mem_filter, S', Finset.mem_erase]
          constructor
          · rintro ⟨⟨_, _, hyS⟩, hfy⟩
            exact ⟨hyS, hfy⟩
          · rintro ⟨hyS, hfy⟩
            refine ⟨⟨?_, ?_, hyS⟩, hfy⟩
            · intro h; subst h; exact hfx ((hf x).symm.trans hfy).symm
            · intro h; subst h; exact hfx hfy
        rw [hcard_S, ← hfilt_eq]
        exact (Nat.ModEq.add_right 2 ih').trans (by simp [Nat.ModEq])
  have h1 := hmain Finset.univ (fun _ _ => Finset.mem_univ _)
  rw [Finset.card_univ, ← Fintype.card_subtype] at h1
  exact h1

/-- `lem:step`: `Fintype.card (G F HP ℓ.1) ≡ Fintype.card (G F HP (ℓ.1 + 1)) [MOD 2]`. -/
theorem lem_step {s M m : ℕ} (F : FlagData s M) (HP : HeightPartition F m) (ℓ : Fin m) :
    Fintype.card (G F HP ℓ.1) ≡ Fintype.card (G F HP (ℓ.1 + 1)) [MOD 2] := by
  classical
  obtain ⟨u, v, huv, hP⟩ := HP.pair_elems ℓ
  let φ : G F HP ℓ.1 → G F HP ℓ.1 := fun ⟨T, hT, hgood, hprev⟩ =>
    ⟨swapTree u v T, swapTree_isTree hT (Finset.mem_univ u) (Finset.mem_univ v),
      swapTree_good F HP huv hP hT hgood (fun r hr => hprev r hr),
      fun r hr => by
        have hr' : r < ℓ := Fin.lt_def.mpr hr
        have hPr := hprev r hr
        have hdisj : Disjoint (HP.P r) (HP.P ℓ) := HP.disj (ne_of_lt hr')
        have hu_not : u ∉ HP.P r := fun h =>
          Finset.disjoint_left.mp hdisj h (hP ▸ Finset.mem_insert_self u {v})
        have hv_not : v ∉ HP.P r := fun h =>
          Finset.disjoint_left.mp hdisj h
            (hP ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
        have him : (HP.P r).image (Equiv.swap u v) = HP.P r := by
          ext x; simp only [Finset.mem_image]
          constructor
          · rintro ⟨y, hy, rfl⟩
            have hyu : y ≠ u := fun h => hu_not (h ▸ hy)
            have hyv : y ≠ v := fun h => hv_not (h ▸ hy)
            simpa [Equiv.swap_apply_of_ne_of_ne hyu hyv] using hy
          · intro hx
            have hxu : x ≠ u := fun h => hu_not (h ▸ hx)
            have hxv : x ≠ v := fun h => hv_not (h ▸ hx)
            exact ⟨x, hx, Equiv.swap_apply_of_ne_of_ne hxu hxv⟩
        exact him ▸ Finset.mem_image_of_mem _ hPr⟩
  have hφ : ∀ x, φ (φ x) = x := fun ⟨T, hT, hgood, hprev⟩ => by
    apply Subtype.ext
    exact swapTree_involutive u v T
  have hmod := involution_card_mod_two φ hφ
  have heq_card :
      Fintype.card {x : G F HP ℓ.1 // φ x = x} = Fintype.card (G F HP (ℓ.1 + 1)) := by
    apply Fintype.card_congr
    refine
      { toFun := fun ⟨⟨T, hT, hgood, hprev⟩, hfix⟩ =>
          ⟨T, hT, hgood, fun r hr => by
            rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hr) with hlt | heq
            · exact hprev r hlt
            · have hrℓ : r = ℓ := Fin.ext heq
              subst hrℓ
              have hswap : swapTree u v T = T := congrArg Subtype.val hfix
              exact hP ▸
                (lem_transposition hT (Finset.mem_univ u) (Finset.mem_univ v) huv).mp hswap⟩
        invFun := fun ⟨T, hT, hgood, hprev⟩ =>
          ⟨⟨T, hT, hgood, fun r hr => hprev r (Nat.lt_succ_of_lt hr)⟩, by
            apply Subtype.ext
            exact (lem_transposition hT (Finset.mem_univ u) (Finset.mem_univ v) huv).mpr
              (hP ▸ hprev ℓ (Nat.lt_succ_self ℓ.1))⟩
        left_inv := fun ⟨⟨T, hT, hgood, hprev⟩, hfix⟩ => rfl
        right_inv := fun ⟨T, hT, hgood, hprev⟩ => rfl }
  rwa [heq_card] at hmod

end StepAndParity

section BaseCountAndParity

open scoped Nat

noncomputable scoped instance instFintypeTreeSubtype {α : Type*} [Fintype α] [DecidableEq α]
    (A : Finset α) : Fintype {T : Finset (Finset α) // IsTree A T} := by
  classical
  infer_instance

noncomputable scoped instance instFintypeGoodTreeSubtype {s M : ℕ} (F : FlagData s M) :
    Fintype {T : Finset (Finset (Fin M)) // IsTree Finset.univ T ∧ IsGood F T} := by
  classical
  infer_instance

lemma lem_last_good {s M m : ℕ} (F : FlagData s M) (HP : HeightPartition F m)
    {T : Finset (Finset (Fin M))} (hT : IsTree Finset.univ T)
    (hall : ∀ r : Fin m, HP.P r ∈ T) :
    IsGood F T := by
  intro C hC C' hC' C'' hC'' hunion hdisj hcard
  rcases Nat.lt_or_ge C'.card 2 with hlt | hge
  · have hC'ne : C'.Nonempty := (hT.subset_and_nonempty C' hC').2
    have hC'1 : C'.card = 1 := by have := hC'ne.card_pos; omega
    have hC''1 : C''.card = 1 := hcard ▸ hC'1
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hC'1
    obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hC''1
    have hxy : x ≠ y := fun heq => Finset.disjoint_left.mp hdisj
      (hx ▸ Finset.mem_singleton_self x) (heq ▸ hy ▸ Finset.mem_singleton_self y)
    have hC2 : C.card = 2 := by
      rw [← hunion, Finset.card_union_of_disjoint hdisj, hC'1, hC''1]
    obtain ⟨r, hxr⟩ := HP.cover x
    have hxC : x ∈ C := hunion ▸ Finset.mem_union_left _ (hx ▸ Finset.mem_singleton_self x)
    have hC_eq : C = HP.P r := by
      rcases hT.laminar C hC (HP.P r) (hall r) with h1 | h2 | h3
      · exact Finset.eq_of_subset_of_card_le h1 (by rw [HP.card_eq r, hC2])
      · exact (Finset.eq_of_subset_of_card_le h2 (by rw [HP.card_eq r, hC2])).symm
      · exact absurd hxC (Finset.disjoint_right.mp h3 hxr)
    have hyr : y ∈ HP.P r := by
      rw [← hC_eq, ← hunion]
      exact Finset.mem_union_right _ (hy ▸ Finset.mem_singleton_self y)
    rw [hx, hy, bSum, bSum, Finset.sum_singleton, Finset.sum_singleton]
    exact lem_pair_form_self F (HP.same_height r x hxr y hyr)
  · have hsnd_zero : ∀ S ∈ T, 2 ≤ S.card → (bSum F S).2 = 0 := by
      intro S hS hS2
      let R := Finset.univ.filter (fun r : Fin m => HP.P r ⊆ S)
      have hS_eq : S = R.biUnion HP.P := by
        ext x
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, R]
        constructor
        · intro hxS
          obtain ⟨r, hxr⟩ := HP.cover x
          refine ⟨r, ?_, hxr⟩
          rcases hT.laminar (HP.P r) (hall r) S hS with h1 | h2 | h3
          · exact h1
          · exact (Finset.eq_of_subset_of_card_le h2
              (by rw [HP.card_eq r]; exact hS2)).symm ▸ Finset.Subset.rfl
          · exact absurd hxr (Finset.disjoint_right.mp h3 hxS)
        · rintro ⟨r, hsub, hxr⟩
          exact hsub hxr
      rw [bSum, hS_eq, Finset.sum_biUnion (fun r₁ _ r₂ _ hne => HP.disj hne), Prod.snd_sum]
      apply Finset.sum_eq_zero
      intro r _
      obtain ⟨a, b, hab, hPr⟩ := HP.pair_elems r
      rw [hPr, Finset.sum_pair hab]
      have hsum := lem_pair_sum F (HP.same_height r a (hPr ▸ Finset.mem_insert_self a {b})
        b (hPr ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)))
      exact congrArg Prod.snd hsum
    have hC'0 := hsnd_zero C' hC' hge
    have hC''0 := hsnd_zero C'' hC'' (hcard ▸ hge)
    simp only [form, hC'0, hC''0, LinearMap.zero_apply, add_zero]

noncomputable def HeightPartition.proj {s M m : ℕ} {F : FlagData s M}
    (HP : HeightPartition F m) (x : Fin M) : Fin m :=
  Classical.choose (HP.cover x)

lemma HeightPartition.mem_proj {s M m : ℕ} {F : FlagData s M}
    (HP : HeightPartition F m) (x : Fin M) :
    x ∈ HP.P (HP.proj x) :=
  Classical.choose_spec (HP.cover x)

lemma HeightPartition.mem_iff_proj {s M m : ℕ} {F : FlagData s M}
    (HP : HeightPartition F m) (x : Fin M) (r : Fin m) :
    x ∈ HP.P r ↔ r = HP.proj x := by
  constructor
  · intro hxr
    by_contra hne
    exact Finset.disjoint_left.mp (HP.disj hne) hxr (HP.mem_proj x)
  · rintro rfl
    exact HP.mem_proj x

lemma contractTree_aux {s M m : ℕ} {F : FlagData s M} (HP : HeightPartition F m)
    {A : Finset (Fin M)} {T : Finset (Finset (Fin M))} (hT : IsTree A T)
    (hA2 : 2 ≤ A.card)
    (hsat : ∀ C ∈ T, 2 ≤ C.card → ∀ r : Fin m, HP.P r ⊆ C ∨ Disjoint (HP.P r) C) :
    IsTree (A.image HP.proj)
      ((T.filter (fun C => 2 ≤ C.card)).image (Finset.image HP.proj)) := by
  induction hT with
  | leaf x => simp at hA2
  | node hdisj hunion hce hT' hT'' ih1 ih2 =>
    rename_i A A' A'' T' T''
    have hpos : 0 < A'.card := hT'.nonempty.card_pos
    rcases Nat.lt_or_ge A'.card 2 with hlt | hge
    · have hc1 : A'.card = 1 := by omega
      have hc2 : A''.card = 1 := by omega
      have hA_eq2 : A.card = 2 := by
        rw [← hunion, Finset.card_union_of_disjoint hdisj, hc1, hc2]
      obtain ⟨x, hxA⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
      have hA_Pr : A = HP.P (HP.proj x) := by
        rcases hsat A (Finset.mem_insert_self _ _) hA2 (HP.proj x) with h1 | h2
        · exact (Finset.eq_of_subset_of_card_le h1
            (by rw [HP.card_eq, hA_eq2])).symm
        · exact absurd (HP.mem_proj x) (Finset.disjoint_right.mp h2 hxA)
      have him_A : A.image HP.proj = {HP.proj x} := by
        ext r; simp only [Finset.mem_image, Finset.mem_singleton]
        constructor
        · rintro ⟨y, hyA, rfl⟩
          rw [hA_Pr, HP.mem_iff_proj] at hyA
          exact hyA.symm
        · rintro rfl
          exact ⟨x, hxA, rfl⟩
      have hfilt : (insert A (T' ∪ T'')).filter (fun C => 2 ≤ C.card) = {A} := by
        ext C; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_union,
          Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | hC | hC, hC2⟩
          · rfl
          · have := Finset.card_le_card (hT'.subset_and_nonempty C hC).1
            omega
          · have := Finset.card_le_card (hT''.subset_and_nonempty C hC).1
            omega
        · rintro rfl
          exact ⟨Or.inl rfl, hA2⟩
      rw [hfilt, Finset.image_singleton, him_A]
      exact IsTree.leaf (HP.proj x)
    · have hge2 : 2 ≤ A''.card := hce ▸ hge
      have hsat1 : ∀ C ∈ T', 2 ≤ C.card → ∀ r, HP.P r ⊆ C ∨ Disjoint (HP.P r) C :=
        fun C hC hC2 r => hsat C (Finset.mem_insert_of_mem (Finset.mem_union_left _ hC)) hC2 r
      have hsat2 : ∀ C ∈ T'', 2 ≤ C.card → ∀ r, HP.P r ⊆ C ∨ Disjoint (HP.P r) C :=
        fun C hC hC2 r => hsat C (Finset.mem_insert_of_mem (Finset.mem_union_right _ hC)) hC2 r
      have ih1' := ih1 hge hsat1
      have ih2' := ih2 hge2 hsat2
      have hdisj_im : Disjoint (A'.image HP.proj) (A''.image HP.proj) := by
        rw [Finset.disjoint_left]
        intro r hr1 hr2
        obtain ⟨x, hxA', rfl⟩ := Finset.mem_image.mp hr1
        obtain ⟨y, hyA'', heq⟩ := Finset.mem_image.mp hr2
        have hPr_sub1 : HP.P (HP.proj x) ⊆ A' := by
          rcases hsat1 A' hT'.root_mem hge (HP.proj x) with h1 | h2
          · exact h1
          · exact absurd (HP.mem_proj x) (Finset.disjoint_right.mp h2 hxA')
        have hPr_sub2 : HP.P (HP.proj x) ⊆ A'' := by
          rcases hsat2 A'' hT''.root_mem hge2 (HP.proj x) with h1 | h2
          · exact h1
          · exact absurd (heq ▸ HP.mem_proj y) (Finset.disjoint_right.mp h2 hyA'')
        exact Finset.disjoint_left.mp hdisj (hPr_sub1 (HP.mem_proj x)) (hPr_sub2 (HP.mem_proj x))
      have hunion_im : A'.image HP.proj ∪ A''.image HP.proj = A.image HP.proj := by
        rw [← Finset.image_union, hunion]
      have hcard_im : (A'.image HP.proj).card = (A''.image HP.proj).card := by
        have hsat_card : ∀ (B : Finset (Fin M)),
            (∀ r : Fin m, HP.P r ⊆ B ∨ Disjoint (HP.P r) B) →
            B.card = 2 * (B.image HP.proj).card := by
          intro B hB
          have hB_eq : B = (B.image HP.proj).biUnion HP.P := by
            ext x; simp only [Finset.mem_biUnion, Finset.mem_image]
            constructor
            · intro hxB
              exact ⟨HP.proj x, ⟨x, hxB, rfl⟩, HP.mem_proj x⟩
            · rintro ⟨r, ⟨y, hyB, rfl⟩, hxr⟩
              rcases hB (HP.proj y) with h1 | h2
              · exact h1 hxr
              · exact absurd (HP.mem_proj y) (Finset.disjoint_right.mp h2 hyB)
          conv_lhs => rw [hB_eq]
          rw [Finset.card_biUnion (fun r₁ _ r₂ _ hne => HP.disj hne)]
          simp [HP.card_eq, mul_comm]
        have hc1 := hsat_card A' (hsat1 A' hT'.root_mem hge)
        have hc2 := hsat_card A'' (hsat2 A'' hT''.root_mem hge2)
        omega
      have hfilt_eq :
          (insert A (T' ∪ T'')).filter (fun C => 2 ≤ C.card) =
            insert A (T'.filter (fun C => 2 ≤ C.card) ∪
              T''.filter (fun C => 2 ≤ C.card)) := by
        ext C
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_union]
        constructor
        · rintro ⟨rfl | h | h, hc⟩ <;> tauto
        · rintro (rfl | ⟨h, hc⟩ | ⟨h, hc⟩)
          · exact ⟨Or.inl rfl, hA2⟩
          · exact ⟨Or.inr (Or.inl h), hc⟩
          · exact ⟨Or.inr (Or.inr h), hc⟩
      rw [hfilt_eq, Finset.image_insert, Finset.image_union]
      exact IsTree.node hdisj_im hunion_im hcard_im ih1' ih2'

lemma expandTree_aux {s M m : ℕ} {F : FlagData s M} (HP : HeightPartition F m)
    {S : Finset (Fin m)} {T₀ : Finset (Finset (Fin m))} (hT₀ : IsTree S T₀) :
    IsTree (S.biUnion HP.P)
      ((T₀.image (fun U => U.biUnion HP.P)) ∪
        (S.biUnion HP.P).image (fun x => ({x} : Finset (Fin M)))) := by
  induction hT₀ with
  | leaf r =>
    obtain ⟨u, v, huv, hPr⟩ := HP.pair_elems r
    have hdisj : Disjoint ({u} : Finset (Fin M)) {v} := Finset.disjoint_singleton.mpr huv
    have htree := IsTree.node hdisj rfl (by simp) (IsTree.leaf u) (IsTree.leaf v)
    have h1 : ({r} : Finset (Fin m)).biUnion HP.P = {u, v} := by simp [hPr]
    have h2 : ({{r}} : Finset (Finset (Fin m))).image (fun U => U.biUnion HP.P) ∪
        ({u, v} : Finset (Fin M)).image (fun x => ({x} : Finset (Fin M))) =
        insert {u, v} ({{u}} ∪ {{v}}) := by
      rw [Finset.image_singleton, Finset.singleton_biUnion, hPr]
      ext C
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_insert,
        or_and_right, exists_or, exists_eq_left]
      tauto
    rw [h1, h2]
    exact htree
  | node hdisj hunion hce hT' hT'' ih1 ih2 =>
    rename_i S S' S'' T' T''
    have hdisj' : Disjoint (S'.biUnion HP.P) (S''.biUnion HP.P) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      obtain ⟨r₁, hr₁, hxr₁⟩ := Finset.mem_biUnion.mp hx1
      obtain ⟨r₂, hr₂, hxr₂⟩ := Finset.mem_biUnion.mp hx2
      have heq : r₁ = r₂ := by
        rw [HP.mem_iff_proj] at hxr₁ hxr₂
        exact hxr₁.trans hxr₂.symm
      subst heq
      exact Finset.disjoint_left.mp hdisj hr₁ hr₂
    have hunion' : S'.biUnion HP.P ∪ S''.biUnion HP.P = S.biUnion HP.P := by
      rw [← Finset.union_biUnion, hunion]
    have hcard' : (S'.biUnion HP.P).card = (S''.biUnion HP.P).card := by
      rw [Finset.card_biUnion (fun r₁ _ r₂ _ hne => HP.disj hne),
        Finset.card_biUnion (fun r₁ _ r₂ _ hne => HP.disj hne)]
      simp [HP.card_eq, hce]
    have hset : (insert S (T' ∪ T'')).image (fun U => U.biUnion HP.P) ∪
        (S.biUnion HP.P).image (fun x => ({x} : Finset (Fin M))) =
        insert (S.biUnion HP.P)
          ((T'.image (fun U => U.biUnion HP.P) ∪
            (S'.biUnion HP.P).image (fun x => ({x} : Finset (Fin M)))) ∪
          (T''.image (fun U => U.biUnion HP.P) ∪
            (S''.biUnion HP.P).image (fun x => ({x} : Finset (Fin M))))) := by
      rw [Finset.image_insert, Finset.image_union, ← hunion']
      ext C
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_image, or_and_right, exists_or]
      aesop
    rw [hset]
    exact IsTree.node hdisj' hunion' hcard' ih1 ih2

lemma G_last_card_eq {s M m : ℕ} (F : FlagData s M) (HP : HeightPartition F m)
    (hm : 1 ≤ m) :
    Fintype.card (G F HP m) =
      Fintype.card {T₀ : Finset (Finset (Fin m)) //
        IsTree (Finset.univ : Finset (Fin m)) T₀} := by
  classical
  have hM_eq : M = 2 * m := by
    have huniv : (Finset.univ : Finset (Fin M)) = Finset.univ.biUnion HP.P := by
      ext x; simp [HP.cover x]
    have hc := congrArg Finset.card huniv
    rw [Finset.card_univ, Fintype.card_fin,
      Finset.card_biUnion (fun r₁ _ r₂ _ hne => HP.disj hne)] at hc
    simp [HP.card_eq] at hc
    linarith
  have hM2 : 2 ≤ (Finset.univ : Finset (Fin M)).card := by
    rw [Finset.card_univ, Fintype.card_fin, hM_eq]; omega
  have him_univ : (Finset.univ : Finset (Fin M)).image HP.proj = Finset.univ := by
    ext r; simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
    obtain ⟨u, _, _, hPr⟩ := HP.pair_elems r
    exact ⟨u, ((HP.mem_iff_proj u r).mp (hPr ▸ Finset.mem_insert_self u _)).symm⟩
  have hbi_univ : (Finset.univ : Finset (Fin m)).biUnion HP.P = Finset.univ := by
    ext x; simp [HP.cover x]
  apply Fintype.card_congr
  refine
    { toFun := fun ⟨T, hT, _, hall⟩ =>
        ⟨(T.filter (fun C => 2 ≤ C.card)).image (Finset.image HP.proj), by
          rw [← him_univ]
          apply contractTree_aux HP hT hM2
          intro C hC hC2 r
          rcases hT.laminar (HP.P r) (hall r r.isLt) C hC with h1 | h2 | h3
          · exact Or.inl h1
          · exact Or.inl ((Finset.eq_of_subset_of_card_le h2
              (by rw [HP.card_eq r]; exact hC2)).symm ▸ Finset.Subset.rfl)
          · exact Or.inr h3⟩
      invFun := fun ⟨T₀, hT₀⟩ =>
        ⟨(T₀.image (fun U => U.biUnion HP.P)) ∪
          Finset.univ.image (fun x : Fin M => ({x} : Finset (Fin M))),
          by
            have h := expandTree_aux HP hT₀
            rwa [hbi_univ] at h,
          lem_last_good F HP
            (by have h := expandTree_aux HP hT₀; rwa [hbi_univ] at h)
            (fun r => Finset.mem_union_left _ (Finset.mem_image.mpr
              ⟨{r}, hT₀.singleton_mem r (Finset.mem_univ r), by simp⟩)),
          fun r _ => Finset.mem_union_left _ (Finset.mem_image.mpr
            ⟨{r}, hT₀.singleton_mem r (Finset.mem_univ r), by simp⟩)⟩
      left_inv := fun ⟨T, hT, hgood, hall⟩ => by
        apply Subtype.ext
        ext C
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter]
        constructor
        · rintro (⟨S, ⟨D, ⟨hDT, hD2⟩, rfl⟩, rfl⟩ | ⟨x, _, rfl⟩)
          · have hD_eq : (D.image HP.proj).biUnion HP.P = D := by
              ext y
              simp only [Finset.mem_biUnion, Finset.mem_image]
              constructor
              · rintro ⟨r, ⟨z, hzD, rfl⟩, hyr⟩
                rcases hT.laminar (HP.P (HP.proj z)) (hall (HP.proj z) (HP.proj z).isLt)
                    D hDT with h1 | h2 | h3
                · exact h1 hyr
                · have hc := HP.card_eq (HP.proj z)
                  exact (Finset.eq_of_subset_of_card_le h2 (by omega)) ▸ hyr
                · exact absurd (HP.mem_proj z) (Finset.disjoint_right.mp h3 hzD)
              · intro hyD
                exact ⟨HP.proj y, ⟨y, hyD, rfl⟩, HP.mem_proj y⟩
            rwa [hD_eq]
          · exact hT.singleton_mem x (Finset.mem_univ x)
        · intro hCT
          rcases Nat.lt_or_ge C.card 2 with hlt | hge
          · have hCne := (hT.subset_and_nonempty C hCT).2
            have hC1 : C.card = 1 := by have := hCne.card_pos; omega
            obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hC1
            exact Or.inr ⟨x, Finset.mem_univ x, rfl⟩
          · refine Or.inl ⟨C.image HP.proj, ⟨C, ⟨hCT, hge⟩, rfl⟩, ?_⟩
            ext y
            simp only [Finset.mem_biUnion, Finset.mem_image]
            constructor
            · rintro ⟨r, ⟨z, hzC, rfl⟩, hyr⟩
              rcases hT.laminar (HP.P (HP.proj z)) (hall (HP.proj z) (HP.proj z).isLt)
                  C hCT with h1 | h2 | h3
              · exact h1 hyr
              · have hc := HP.card_eq (HP.proj z)
                exact (Finset.eq_of_subset_of_card_le h2 (by omega)) ▸ hyr
              · exact absurd (HP.mem_proj z) (Finset.disjoint_right.mp h3 hzC)
            · intro hyC
              exact ⟨HP.proj y, ⟨y, hyC, rfl⟩, HP.mem_proj y⟩
      right_inv := fun ⟨T₀, hT₀⟩ => by
        apply Subtype.ext
        ext U
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_union]
        constructor
        · rintro ⟨C, ⟨(⟨V, hVT₀, rfl⟩ | ⟨x, _, rfl⟩), hC2⟩, rfl⟩
          · have hV_eq : (V.biUnion HP.P).image HP.proj = V := by
              ext r
              simp only [Finset.mem_image, Finset.mem_biUnion]
              constructor
              · rintro ⟨y, ⟨r', hr'V, hyr'⟩, rfl⟩
                rw [HP.mem_iff_proj] at hyr'
                exact hyr' ▸ hr'V
              · intro hrV
                obtain ⟨u, _, _, hPr⟩ := HP.pair_elems r
                exact ⟨u, ⟨r, hrV, hPr ▸ Finset.mem_insert_self u _⟩,
                  (HP.mem_iff_proj u r).mp (hPr ▸ Finset.mem_insert_self u _) |>.symm⟩
            rwa [hV_eq]
          · simp at hC2
        · intro hUT₀
          have hUne := (hT₀.subset_and_nonempty U hUT₀).2
          have hU2 : 2 ≤ (U.biUnion HP.P).card := by
            rw [Finset.card_biUnion (fun r₁ _ r₂ _ hne => HP.disj hne)]
            obtain ⟨r, hrU⟩ := hUne
            have h1 := Finset.single_le_sum (f := fun u => (HP.P u).card)
              (fun _ _ => Nat.zero_le _) hrU
            rw [HP.card_eq r] at h1
            exact h1
          refine ⟨U.biUnion HP.P, ⟨Or.inl ⟨U, hUT₀, rfl⟩, hU2⟩, ?_⟩
          ext r
          simp only [Finset.mem_image, Finset.mem_biUnion]
          constructor
          · rintro ⟨y, ⟨r', hr'U, hyr'⟩, rfl⟩
            rw [HP.mem_iff_proj] at hyr'
            exact hyr' ▸ hr'U
          · intro hrU
            obtain ⟨u, _, _, hPr⟩ := HP.pair_elems r
            exact ⟨u, ⟨r, hrU, hPr ▸ Finset.mem_insert_self u _⟩,
              (HP.mem_iff_proj u r).mp (hPr ▸ Finset.mem_insert_self u _) |>.symm⟩ }

lemma IsTree.eq_singleton_of_card_one {α : Type*} [DecidableEq α]
    {A : Finset α} {T : Finset (Finset α)} (hT : IsTree A T) (hA : A.card = 1) :
    T = {A} := by
  cases hT with
  | leaf x => rfl
  | node hdisj hunion hce hT' hT'' =>
    have h1 := hT'.nonempty.card_pos
    have h2 := hunion ▸ Finset.card_union_of_disjoint hdisj
    omega

lemma IsTree.children_unique {α : Type*} [DecidableEq α]
    {A A₁' A₁'' A₂' A₂'' : Finset α} {T₁' T₁'' T₂' T₂'' : Finset (Finset α)}
    (h1 : IsTree A₁' T₁') (h2 : IsTree A₁'' T₁'')
    (h3 : IsTree A₂' T₂') (h4 : IsTree A₂'' T₂'')
    (hd1 : Disjoint A₁' A₁'') (hu1 : A₁' ∪ A₁'' = A) (hc1 : A₁'.card = A₁''.card)
    (hd2 : Disjoint A₂' A₂'') (hu2 : A₂' ∪ A₂'' = A) (hc2 : A₂'.card = A₂''.card)
    (heq : insert A (T₁' ∪ T₁'') = insert A (T₂' ∪ T₂'')) :
    (A₂' = A₁' ∧ T₂' = T₁' ∧ T₂'' = T₁'') ∨
      (A₂' = A₁'' ∧ T₂' = T₁'' ∧ T₂'' = T₁') := by
  have hA2'_mem : A₂' ∈ insert A (T₁' ∪ T₁'') := by
    rw [heq]
    exact Finset.mem_insert_of_mem (Finset.mem_union_left _ h3.root_mem)
  have hA2'_lt : A₂'.card < A.card := by
    have hpos := h4.nonempty.card_pos
    rw [← hu2, Finset.card_union_of_disjoint hd2, ← hc2]
    omega
  have hA2'_ne : A₂' ≠ A := fun h => by rw [h] at hA2'_lt; exact lt_irrefl _ hA2'_lt
  rw [Finset.mem_insert, Finset.mem_union] at hA2'_mem
  rcases hA2'_mem with h | h | h
  · exact absurd h hA2'_ne
  · have hsub : A₂' ⊆ A₁' := (h1.subset_and_nonempty A₂' h).1
    have hc_eq : A₂'.card = A₁'.card := by
      have hu1' := hu1 ▸ Finset.card_union_of_disjoint hd1
      have hu2' := hu2 ▸ Finset.card_union_of_disjoint hd2
      omega
    have hA_eq : A₂' = A₁' := Finset.eq_of_subset_of_card_le hsub hc_eq.ge
    have hA_eq'' : A₂'' = A₁'':= by
      have hd1' : A₁'' = A \ A₁' := by
        rw [← hu1, Finset.union_sdiff_cancel_left hd1]
      have hd2' : A₂'' = A \ A₂' := by
        rw [← hu2, Finset.union_sdiff_cancel_left hd2]
      rw [hd1', hd2', hA_eq]
    have hT_eq' : T₂' = T₁' := by
      ext X
      constructor
      · intro hX
        have hX_mem : X ∈ insert A (T₁' ∪ T₁'') := by
          rw [heq]; exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hX)
        have hX_sub : X ⊆ A₁' := hA_eq ▸ (h3.subset_and_nonempty X hX).1
        have hX_ne := (h3.subset_and_nonempty X hX).2
        have hX_lt : X.card < A.card := lt_of_le_of_lt (Finset.card_le_card hX_sub)
          (by rw [← hA_eq]; exact hA2'_lt)
        rcases Finset.mem_insert.mp hX_mem with rfl | hX_u
        · exact absurd rfl (ne_of_lt hX_lt)
        · rcases Finset.mem_union.mp hX_u with hX1 | hX2
          · exact hX1
          · obtain ⟨z, hzX⟩ := hX_ne
            exact absurd (hX_sub hzX) (Finset.disjoint_right.mp hd1
              ((h2.subset_and_nonempty X hX2).1 hzX))
      · intro hX
        have hX_mem : X ∈ insert A (T₂' ∪ T₂'') := by
          rw [← heq]; exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hX)
        have hX_sub : X ⊆ A₂' := hA_eq.symm ▸ (h1.subset_and_nonempty X hX).1
        have hX_ne := (h1.subset_and_nonempty X hX).2
        have hX_lt : X.card < A.card := lt_of_le_of_lt (Finset.card_le_card hX_sub) hA2'_lt
        rcases Finset.mem_insert.mp hX_mem with rfl | hX_u
        · exact absurd rfl (ne_of_lt hX_lt)
        · rcases Finset.mem_union.mp hX_u with hX1 | hX2
          · exact hX1
          · obtain ⟨z, hzX⟩ := hX_ne
            exact absurd (hX_sub hzX) (Finset.disjoint_right.mp hd2
              ((h4.subset_and_nonempty X hX2).1 hzX))
    have hT_eq'' : T₂'' = T₁'' := by
      ext X
      constructor
      · intro hX
        have hX_mem : X ∈ insert A (T₁' ∪ T₁'') := by
          rw [heq]; exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hX)
        have hX_sub : X ⊆ A₁'' := hA_eq'' ▸ (h4.subset_and_nonempty X hX).1
        have hX_ne := (h4.subset_and_nonempty X hX).2
        have hX_lt : X.card < A.card := lt_of_le_of_lt (Finset.card_le_card hX_sub)
          (by rw [← hA_eq'', ← hc2]; exact hA2'_lt)
        rcases Finset.mem_insert.mp hX_mem with rfl | hX_u
        · exact absurd rfl (ne_of_lt hX_lt)
        · rcases Finset.mem_union.mp hX_u with hX1 | hX2
          · obtain ⟨z, hzX⟩ := hX_ne
            exact absurd ((h1.subset_and_nonempty X hX1).1 hzX) (Finset.disjoint_right.mp hd1
              (hX_sub hzX))
          · exact hX2
      · intro hX
        have hX_mem : X ∈ insert A (T₂' ∪ T₂'') := by
          rw [← heq]; exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hX)
        have hX_sub : X ⊆ A₂'' := hA_eq''.symm ▸ (h2.subset_and_nonempty X hX).1
        have hX_ne := (h2.subset_and_nonempty X hX).2
        have hX_lt : X.card < A.card := lt_of_le_of_lt (Finset.card_le_card hX_sub)
          (by rw [← hc2]; exact hA2'_lt)
        rcases Finset.mem_insert.mp hX_mem with rfl | hX_u
        · exact absurd rfl (ne_of_lt hX_lt)
        · rcases Finset.mem_union.mp hX_u with hX1 | hX2
          · obtain ⟨z, hzX⟩ := hX_ne
            exact absurd ((h3.subset_and_nonempty X hX1).1 hzX) (Finset.disjoint_right.mp hd2
              (hX_sub hzX))
          · exact hX2
    exact Or.inl ⟨hA_eq, hT_eq', hT_eq''⟩
  · have hsub : A₂' ⊆ A₁'' := (h2.subset_and_nonempty A₂' h).1
    have hc_eq : A₂'.card = A₁''.card := by
      have hu1' := hu1 ▸ Finset.card_union_of_disjoint hd1
      have hu2' := hu2 ▸ Finset.card_union_of_disjoint hd2
      omega
    have hA_eq : A₂' = A₁'' := Finset.eq_of_subset_of_card_le hsub hc_eq.ge
    have hA_eq'' : A₂'' = A₁' := by
      have hd1' : A₁' = A \ A₁'' := by
        rw [← hu1, Finset.union_sdiff_cancel_right hd1]
      have hd2' : A₂'' = A \ A₂' := by
        rw [← hu2, Finset.union_sdiff_cancel_left hd2]
      rw [hd1', hd2', hA_eq]
    have hT_eq' : T₂' = T₁'' := by
      ext X
      constructor
      · intro hX
        have hX_mem : X ∈ insert A (T₁' ∪ T₁'') := by
          rw [heq]; exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hX)
        have hX_sub : X ⊆ A₁'' := hA_eq ▸ (h3.subset_and_nonempty X hX).1
        have hX_ne := (h3.subset_and_nonempty X hX).2
        have hX_lt : X.card < A.card := lt_of_le_of_lt (Finset.card_le_card hX_sub)
          (by rw [← hA_eq]; exact hA2'_lt)
        rcases Finset.mem_insert.mp hX_mem with rfl | hX_u
        · exact absurd rfl (ne_of_lt hX_lt)
        · rcases Finset.mem_union.mp hX_u with hX1 | hX2
          · obtain ⟨z, hzX⟩ := hX_ne
            exact absurd ((h1.subset_and_nonempty X hX1).1 hzX) (Finset.disjoint_right.mp hd1
              (hX_sub hzX))
          · exact hX2
      · intro hX
        have hX_mem : X ∈ insert A (T₂' ∪ T₂'') := by
          rw [← heq]; exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hX)
        have hX_sub : X ⊆ A₂' := hA_eq.symm ▸ (h2.subset_and_nonempty X hX).1
        have hX_ne := (h2.subset_and_nonempty X hX).2
        have hX_lt : X.card < A.card := lt_of_le_of_lt (Finset.card_le_card hX_sub) hA2'_lt
        rcases Finset.mem_insert.mp hX_mem with rfl | hX_u
        · exact absurd rfl (ne_of_lt hX_lt)
        · rcases Finset.mem_union.mp hX_u with hX1 | hX2
          · exact hX1
          · obtain ⟨z, hzX⟩ := hX_ne
            exact absurd (hX_sub hzX) (Finset.disjoint_right.mp hd2
              ((h4.subset_and_nonempty X hX2).1 hzX))
    have hT_eq'' : T₂'' = T₁' := by
      ext X
      constructor
      · intro hX
        have hX_mem : X ∈ insert A (T₁' ∪ T₁'') := by
          rw [heq]; exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hX)
        have hX_sub : X ⊆ A₁' := hA_eq'' ▸ (h4.subset_and_nonempty X hX).1
        have hX_ne := (h4.subset_and_nonempty X hX).2
        have hX_lt : X.card < A.card := lt_of_le_of_lt (Finset.card_le_card hX_sub)
          (by rw [← hA_eq'', ← hc2]; exact hA2'_lt)
        rcases Finset.mem_insert.mp hX_mem with rfl | hX_u
        · exact absurd rfl (ne_of_lt hX_lt)
        · rcases Finset.mem_union.mp hX_u with hX1 | hX2
          · exact hX1
          · obtain ⟨z, hzX⟩ := hX_ne
            exact absurd (hX_sub hzX) (Finset.disjoint_right.mp hd1
              ((h2.subset_and_nonempty X hX2).1 hzX))
      · intro hX
        have hX_mem : X ∈ insert A (T₂' ∪ T₂'') := by
          rw [← heq]; exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hX)
        have hX_sub : X ⊆ A₂'' := hA_eq''.symm ▸ (h1.subset_and_nonempty X hX).1
        have hX_ne := (h1.subset_and_nonempty X hX).2
        have hX_lt : X.card < A.card := lt_of_le_of_lt (Finset.card_le_card hX_sub)
          (by rw [← hc2]; exact hA2'_lt)
        rcases Finset.mem_insert.mp hX_mem with rfl | hX_u
        · exact absurd rfl (ne_of_lt hX_lt)
        · rcases Finset.mem_union.mp hX_u with hX1 | hX2
          · obtain ⟨z, hzX⟩ := hX_ne
            exact absurd ((h3.subset_and_nonempty X hX1).1 hzX) (Finset.disjoint_right.mp hd2
              (hX_sub hzX))
          · exact hX2
    exact Or.inr ⟨hA_eq, hT_eq', hT_eq''⟩

lemma tree_count_pow_two {α : Type*} [Fintype α] [DecidableEq α] :
    ∀ k : ℕ, ∀ A : Finset α, A.card = 2 ^ k →
      2 ^ (2 ^ k - 1) * Fintype.card {T : Finset (Finset α) // IsTree A T} = (2 ^ k)! := by
  classical
  intro k
  induction k with
  | zero =>
    intro A hA
    simp only [pow_zero, Nat.sub_self, Nat.factorial_one, one_mul]
    have hcard1 : Fintype.card {T : Finset (Finset α) // IsTree A T} = 1 := by
      rw [Fintype.card_eq_one_iff]
      refine ⟨⟨{A}, ?_⟩, fun ⟨T, hT⟩ => Subtype.ext (hT.eq_singleton_of_card_one hA)⟩
      obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hA
      exact IsTree.leaf x
    exact hcard1
  | succ k ih =>
    intro A hA
    let m := 2 ^ k
    have hm_pos : 0 < m := pow_pos (by omega) k
    let Trees (B : Finset α) : Finset (Finset (Finset α)) :=
      (B.powerset).powerset.filter (fun T => IsTree B T)
    have hTrees_card : ∀ B : Finset α,
        (Trees B).card = Fintype.card {T : Finset (Finset α) // IsTree B T} := by
      intro B
      rw [← Fintype.card_coe]
      apply Fintype.card_congr
      refine
        { toFun := fun ⟨T, hT⟩ => ⟨T, (Finset.mem_filter.mp hT).2⟩
          invFun := fun ⟨T, hT⟩ => ⟨T, Finset.mem_filter.mpr
            ⟨Finset.mem_powerset.mpr (fun C hC =>
              Finset.mem_powerset.mpr (hT.subset_and_nonempty C hC).1), hT⟩⟩
          left_inv := fun ⟨T, _⟩ => rfl
          right_inv := fun ⟨T, _⟩ => rfl }
    let Triples : Finset (Finset α × Finset (Finset α) × Finset (Finset α)) :=
      (A.powersetCard m).biUnion (fun B =>
        (Trees B).biUnion (fun T' =>
          (Trees (A \ B)).image (fun T'' => (B, T', T''))))
    have hTriples_card : Triples.card =
        ∑ B ∈ A.powersetCard m, (Trees B).card * (Trees (A \ B)).card := by
      rw [Finset.card_biUnion]
      · apply Finset.sum_congr rfl
        intro B _
        rw [Finset.card_biUnion]
        · rw [Finset.sum_congr rfl (fun T' _ => Finset.card_image_of_injective _
            (fun x y h => by injection h with _ h'; injection h')),
            Finset.sum_const, smul_eq_mul, mul_comm]
        · intro T₁ _ T₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp1
          obtain ⟨_, _, heq⟩ := Finset.mem_image.mp hp2
          injection heq with _ heq'
          injection heq' with heq'' _
          exact hne heq''.symm
      · intro B₁ _ B₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        obtain ⟨T₁, _, hp1'⟩ := Finset.mem_biUnion.mp hp1
        obtain ⟨T₂, _, hp2'⟩ := Finset.mem_biUnion.mp hp2
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp1'
        obtain ⟨_, _, heq⟩ := Finset.mem_image.mp hp2'
        injection heq with heq' _
        exact hne heq'.symm
    let mkTree : Finset α × Finset (Finset α) × Finset (Finset α) → Finset (Finset α) :=
      fun p => insert A (p.2.1 ∪ p.2.2)
    have hfiber : Triples.card = 2 * (Trees A).card := by
      have hmaps : ∀ p ∈ Triples, mkTree p ∈ Trees A := by
        intro p hp
        obtain ⟨B, hB, hp1⟩ := Finset.mem_biUnion.mp hp
        obtain ⟨T', hT', hp2⟩ := Finset.mem_biUnion.mp hp1
        obtain ⟨T'', hT'', rfl⟩ := Finset.mem_image.mp hp2
        rw [Finset.mem_powersetCard] at hB
        have hT't : IsTree B T' := (Finset.mem_filter.mp hT').2
        have hT''t : IsTree (A \ B) T'' := (Finset.mem_filter.mp hT'').2
        have hcard'' : B.card = (A \ B).card := by
          have := Finset.card_sdiff_add_card_eq_card hB.1
          rw [hA, pow_succ, hB.2] at this
          omega
        have htree := IsTree.node disjoint_sdiff_self_right (Finset.union_sdiff_of_subset hB.1)
          hcard'' hT't hT''t
        exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (fun C hC =>
          Finset.mem_powerset.mpr (htree.subset_and_nonempty C hC).1), htree⟩
      rw [Finset.card_eq_sum_card_fiberwise hmaps]
      have hconst : ∀ T ∈ Trees A, (Triples.filter (fun p => mkTree p = T)).card = 2 := by
        intro T hT
        have hTt : IsTree A T := (Finset.mem_filter.mp hT).2
        cases hTt with
        | leaf x =>
          rw [Finset.card_singleton, pow_succ] at hA
          omega
        | node hdisj hunion hce hT' hT'' =>
          rename_i A' A'' T' T''
          have hA'm : A'.card = m := by
            have := hunion ▸ Finset.card_union_of_disjoint hdisj
            rw [hA, pow_succ, hce] at this
            omega
          have hA''m : A''.card = m := hce ▸ hA'm
          have hne_pair : (A', T', T'') ≠ (A'', T'', T') := by
            intro heq
            have hAeq : A' = A'' := (Prod.ext_iff.mp heq).1
            obtain ⟨x, hx⟩ := hT'.nonempty
            exact Finset.disjoint_left.mp hdisj hx (hAeq ▸ hx)
          have hfilt_eq : Triples.filter (fun p => mkTree p = insert A (T' ∪ T'')) =
              {(A', T', T''), (A'', T'', T')} := by
            ext ⟨B, S', S''⟩
            dsimp only [Triples]
            simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
              Finset.mem_biUnion, Finset.mem_image, Finset.mem_powersetCard, Prod.mk.injEq]
            constructor
            · rintro ⟨⟨B', ⟨hB'sub, hB'card⟩, S₁, hS₁, S₂, hS₂, hEq⟩, hmk⟩
              rcases hEq with ⟨rfl, rfl, rfl⟩
              have hS₁t : IsTree B' S₁ := (Finset.mem_filter.mp hS₁).2
              have hS₂t : IsTree (A \ B') S₂ := (Finset.mem_filter.mp hS₂).2
              have hcard'' : B'.card = (A \ B').card := by
                have := Finset.card_sdiff_add_card_eq_card hB'sub
                rw [hA, pow_succ, hB'card] at this
                omega
              rcases IsTree.children_unique hT' hT'' hS₁t hS₂t hdisj hunion hce
                  disjoint_sdiff_self_right (Finset.union_sdiff_of_subset hB'sub) hcard''
                  hmk.symm with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
              · exact Or.inl ⟨h1, h2, h3⟩
              · exact Or.inr ⟨h1, h2, h3⟩
            · rintro (⟨hB, hS', hS''⟩ | ⟨hB, hS', hS''⟩)
              · rw [hB, hS', hS'']
                refine ⟨⟨A', ⟨hunion ▸ Finset.subset_union_left, hA'm⟩, T',
                  Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (fun C hC =>
                    Finset.mem_powerset.mpr (hT'.subset_and_nonempty C hC).1), hT'⟩,
                  T'', ?_, ⟨rfl, rfl, rfl⟩⟩, rfl⟩
                have hA''_eq : A \ A' = A'' := by
                  rw [← hunion, Finset.union_sdiff_cancel_left hdisj]
                rw [hA''_eq]
                exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (fun C hC =>
                  Finset.mem_powerset.mpr (hT''.subset_and_nonempty C hC).1), hT''⟩
              · rw [hB, hS', hS'']
                refine ⟨⟨A'', ⟨hunion ▸ Finset.subset_union_right, hA''m⟩, T'',
                  Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (fun C hC =>
                    Finset.mem_powerset.mpr (hT''.subset_and_nonempty C hC).1), hT''⟩,
                  T', ?_, ⟨rfl, rfl, rfl⟩⟩, ?_⟩
                · have hA'_eq : A \ A'' = A' := by
                    rw [← hunion, Finset.union_sdiff_cancel_right hdisj]
                  rw [hA'_eq]
                  exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (fun C hC =>
                    Finset.mem_powerset.mpr (hT'.subset_and_nonempty C hC).1), hT'⟩
                · simp [mkTree, Finset.union_comm]
          rw [hfilt_eq, Finset.card_pair hne_pair]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm]
    rw [← hTrees_card A]
    have hmul : 2 ^ (2 ^ (k + 1) - 1) * (Trees A).card =
        2 ^ (2 * (m - 1)) * (2 * (Trees A).card) := by
      have hexp : 2 ^ (k + 1) - 1 = 2 * (m - 1) + 1 := by
        rw [pow_succ]; omega
      rw [hexp, pow_add, pow_one]
      ring
    rw [hmul, ← hfiber, hTriples_card]
    have hterm : ∀ B ∈ A.powersetCard m,
        2 ^ (2 * (m - 1)) * ((Trees B).card * (Trees (A \ B)).card) = (m !) ^ 2 := by
      intro B hB
      rw [Finset.mem_powersetCard] at hB
      have hB' : (A \ B).card = m := by
        have := Finset.card_sdiff_add_card_eq_card hB.1
        rw [hA, pow_succ, hB.2] at this
        omega
      have ih1 := ih B hB.2
      have ih2 := ih (A \ B) hB'
      rw [← hTrees_card B] at ih1
      rw [← hTrees_card (A \ B)] at ih2
      calc 2 ^ (2 * (m - 1)) * ((Trees B).card * (Trees (A \ B)).card)
          = (2 ^ (m - 1) * (Trees B).card) * (2 ^ (m - 1) * (Trees (A \ B)).card) := by
            rw [two_mul, pow_add]; ring
        _ = m ! * m ! := by rw [ih1, ih2]
        _ = (m !) ^ 2 := (sq (m !)).symm
    rw [Finset.mul_sum]
    calc ∑ B ∈ A.powersetCard m, 2 ^ (2 * (m - 1)) * ((Trees B).card * (Trees (A \ B)).card)
        = ∑ _B ∈ A.powersetCard m, (m !) ^ 2 := Finset.sum_congr rfl hterm
      _ = (A.powersetCard m).card * (m !) ^ 2 := by rw [Finset.sum_const, smul_eq_mul]
      _ = Nat.choose (2 * m) m * (m !) ^ 2 := by
        rw [Finset.card_powersetCard, hA, pow_succ, mul_comm m 2]
      _ = (2 * m)! := by
        rw [sq, ← mul_assoc,
          ← Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ 2 * m)]
        have hsub : 2 * m - m = m := by omega
        rw [hsub]
      _ = (2 ^ (k + 1))! := by rw [pow_succ, mul_comm m 2]

lemma odd_tree_count_pow_two (k : ℕ) :
    Odd (Fintype.card {T : Finset (Finset (Fin (2 ^ k))) //
      IsTree (Finset.univ : Finset (Fin (2 ^ k))) T}) := by
  let c := Fintype.card {T : Finset (Finset (Fin (2 ^ k))) //
    IsTree (Finset.univ : Finset (Fin (2 ^ k))) T}
  have hmul : 2 ^ (2 ^ k - 1) * c = (2 ^ k)! :=
    tree_count_pow_two k (Finset.univ : Finset (Fin (2 ^ k))) (by simp)
  have hc_ne : c ≠ 0 := by
    intro hc0
    rw [hc0, mul_zero] at hmul
    exact (Nat.factorial_ne_zero (2 ^ k)) hmul.symm
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hval := congrArg (padicValNat 2) hmul
  rw [padicValNat.mul (pow_ne_zero _ (by decide)) hc_ne,
    padicValNat.pow (a := 2) (n := 2 ^ k - 1),
    padicValNat.self (by decide), mul_one] at hval
  have hfac : padicValNat 2 ((2 ^ k)!) = 2 ^ k - 1 := by
    rw [padicValNat_factorial (p := 2) (n := 2 ^ k) (b := k + 1)
      (by rw [Nat.log_pow (by decide) k]; exact Nat.lt_succ_self k)]
    have hsum : ∑ i ∈ Finset.Ico 1 (k + 1), 2 ^ k / 2 ^ i =
        ∑ j ∈ Finset.range k, 2 ^ j := by
      have hterm : ∀ i ∈ Finset.Ico 1 (k + 1), 2 ^ k / 2 ^ i = 2 ^ (k - i) := by
        intro i hi
        rw [Finset.mem_Ico] at hi
        exact Nat.pow_div (by omega : i ≤ k) (by decide : 0 < 2)
      rw [Finset.sum_congr rfl hterm]
      refine Finset.sum_bij (fun i _ => k - i) ?_ ?_ ?_ ?_
      · intro i hi
        rw [Finset.mem_Ico] at hi
        rw [Finset.mem_range]
        omega
      · intro i₁ hi₁ i₂ hi₂ heq
        rw [Finset.mem_Ico] at hi₁ hi₂
        omega
      · intro j hj
        rw [Finset.mem_range] at hj
        exact ⟨k - j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro i _; rfl
    rw [hsum, Nat.geomSum_eq (by omega) k]
    simp
  have hvc : padicValNat 2 c = 0 := by omega
  rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
  intro hdvd
  have hle : 1 ≤ padicValNat 2 c :=
    (padicValNat_dvd_iff_le hc_ne).mp (by simpa using hdvd)
  omega

/-- `lem:last`: `Fintype.card (G F HP m) = (m)! / 2^(m-1)` and is odd when `m = 2^k`. -/
theorem lem_last {s M k : ℕ} (F : FlagData s M) (HP : HeightPartition F (2 ^ k)) :
    Odd (Fintype.card (G F HP (2 ^ k))) := by
  rw [G_last_card_eq F HP (pow_pos Nat.two_pos k)]
  exact odd_tree_count_pow_two k

/-- `prop:parity`: for `m = 2^k`, the number of good trees on `Fin M` is odd. -/
theorem prop_parity {s M k : ℕ} (F : FlagData s M) (HP : HeightPartition F (2 ^ k)) :
    Odd (Fintype.card {T : Finset (Finset (Fin M)) // IsTree Finset.univ T ∧ IsGood F T}) := by
  have hstep : ∀ ℓ : ℕ, ℓ ≤ 2 ^ k →
      Fintype.card (G F HP ℓ) ≡ Fintype.card (G F HP (2 ^ k)) [MOD 2] := by
    intro ℓ hℓ
    have hd : ∀ d : ℕ, ℓ + d ≤ 2 ^ k →
        Fintype.card (G F HP ℓ) ≡ Fintype.card (G F HP (ℓ + d)) [MOD 2] := by
      intro d
      induction d with
      | zero => intro _; rfl
      | succ d ih =>
        intro hld
        have h1 := ih (by omega)
        have h2 := lem_step F HP ⟨ℓ + d, by omega⟩
        exact h1.trans h2
    have hres := hd (2 ^ k - ℓ) (by omega)
    rwa [Nat.add_sub_of_le hℓ] at hres
  have h0 := hstep 0 (Nat.zero_le _)
  have hodd := lem_last F HP
  have hodd0 : Odd (Fintype.card (G F HP 0)) := by
    rw [Nat.odd_iff] at hodd ⊢
    change Fintype.card (G F HP 0) % 2 = Fintype.card (G F HP (2 ^ k)) % 2 at h0
    exact h0.trans hodd
  have heq : Fintype.card (G F HP 0) =
      Fintype.card {T : Finset (Finset (Fin M)) // IsTree Finset.univ T ∧ IsGood F T} := by
    apply Fintype.card_congr
    refine
      { toFun := fun ⟨T, hT, hgood, _⟩ => ⟨T, hT, hgood⟩
        invFun := fun ⟨T, hT, hgood⟩ =>
          ⟨T, hT, hgood, fun _ hr => absurd hr (Nat.not_lt_zero _)⟩
        left_inv := fun ⟨_, _, _, _⟩ => rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
  rwa [← heq]

end BaseCountAndParity


end Part4

namespace Bridge

private lemma part1_W_eq_part2_W {s : ℕ} (a : 𝔽₂ s) (β : 𝔽₂ s →ₗ[ZMod 2] ZMod 2) :
    Part1.W a β = Part2.W s a β := by
  ext x y
  simp only [Part1.W, Part2.W, Matrix.of_apply, Part2.sgnPow_eq_neg_one_pow]

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> [left; right] <;> rfl

private lemma sgnPow_pm_one (x : ZMod 2) : Part2.sgnPow x = 1 ∨ Part2.sgnPow x = -1 := by
  rcases zmod2_eq_zero_or_one x with rfl | rfl
  · left; exact Part2.sgnPow_zero
  · right; exact Part2.sgnPow_one

private noncomputable def bgsSys {s : ℕ} (hs : 2 ≤ s)
    (v : Fin (2 ^ (s - 1)) → 𝔽₂ s) (hv_nonzero : ∀ i, v i ≠ 0) :
    Part3.SignedTransSystem (Fin (2 ^ (s - 1)))
      (Matrix (𝔽₂ s) (𝔽₂ s) ℚ) (Part4.ClassVec s) where
  b := fun i =>
    (Part2.adaptedBasis hs v hv_nonzero ⟨s - 1, by omega⟩ + v i,
     Part2.adaptedDual hs v hv_nonzero ⟨s - 1, by omega⟩ +
       Part2.adaptedDual hs v hv_nonzero
         (Part2.height hs v hv_nonzero (v i) (hv_nonzero i)))
  form := Part2.form
  form_symm := Part2.form_symm
  B := fun i =>
    Part1.B_mat
      (Part1.W (Part2.adaptedBasis hs v hv_nonzero ⟨s - 1, by omega⟩)
        (Part2.adaptedDual hs v hv_nonzero ⟨s - 1, by omega⟩))
      v (fun j => Part2.adaptedDual hs v hv_nonzero
        (Part2.height hs v hv_nonzero (v j) (hv_nonzero j))) i
  isSignedTrans := fun κ X => ∃ c : ℚ, (c = 1 ∨ c = -1) ∧ X = c • Part2.W s κ.1 κ.2
  isSignedTrans_B := fun i => by
    let s_last : Fin s := ⟨s - 1, by omega⟩
    let e_s := Part2.adaptedBasis hs v hv_nonzero s_last
    let e_s_dual := Part2.adaptedDual hs v hv_nonzero s_last
    let η_i := Part2.adaptedDual hs v hv_nonzero
      (Part2.height hs v hv_nonzero (v i) (hv_nonzero i))
    refine ⟨-Part2.sgnPow (η_i e_s), ?_, ?_⟩
    · rcases sgnPow_pm_one (η_i e_s) with h | h <;> [right; left] <;> linarith
    · change -Part1.W e_s e_s_dual * Part1.W (v i) η_i =
        (-Part2.sgnPow (η_i e_s)) • Part2.W s (e_s + v i) (e_s_dual + η_i)
      rw [part1_W_eq_part2_W, part1_W_eq_part2_W, Matrix.neg_mul, Part2.W_mul, neg_smul]
  isSignedTrans_one := ⟨1, Or.inl rfl, by
    change (1 : Matrix (𝔽₂ s) (𝔽₂ s) ℚ) = (1 : ℚ) • Part2.W s 0 0
    rw [one_smul, Part2.W_zero]⟩
  isSignedTrans_mul := by
    rintro κ₁ κ₂ X Y ⟨c₁, hc₁, rfl⟩ ⟨c₂, hc₂, rfl⟩
    refine ⟨c₁ * c₂ * Part2.sgnPow (κ₂.2 κ₁.1), ?_, ?_⟩
    · rcases hc₁ with rfl | rfl <;> rcases hc₂ with rfl | rfl <;>
        rcases sgnPow_pm_one (κ₂.2 κ₁.1) with h | h <;> simp [h]
    · rw [Matrix.smul_mul, Matrix.mul_smul, Part2.W_mul, smul_smul, smul_smul]; rfl
  comm_law := by
    rintro κ₁ κ₂ X Y ⟨c₁, _, rfl⟩ ⟨c₂, _, rfl⟩
    rw [Part2.W_comm s c₂ c₁ κ₂.1 κ₁.1 κ₂.2 κ₁.2, Part2.form_symm]
    rcases zmod2_eq_zero_or_one (Part2.form κ₁ κ₂) with h | h
    · simp [h, Part2.sgnPow_zero]
    · simp [h, Part2.sgnPow_one]

private noncomputable def bgsFlagData {s : ℕ} (hs : 2 ≤ s)
    (v : Fin (2 ^ (s - 1)) → 𝔽₂ s) (hv_nonzero : ∀ i, v i ≠ 0) :
    Part4.FlagData s (2 ^ (s - 1)) where
  e_s := Part2.adaptedBasis hs v hv_nonzero ⟨s - 1, by omega⟩
  s_last := ⟨s - 1, by omega⟩
  eDual := Part2.adaptedDual hs v hv_nonzero
  d := v
  h := fun i => Part2.height hs v hv_nonzero (v i) (hv_nonzero i)
  h_le_last := fun i => Fin.le_def.mpr
    (Nat.le_pred_of_lt (Part2.height hs v hv_nonzero (v i) (hv_nonzero i)).isLt)
  h_eq := fun i => Part2.adaptedDual_height hs v hv_nonzero (v i) (hv_nonzero i)
  h_gt := fun i m hm => Part2.adaptedDual_vanish_gt hs v hv_nonzero (v i) (hv_nonzero i) m hm

private lemma part3IsTree_iff_part4IsTree {α : Type*} [DecidableEq α]
    {A : Finset α} {T : Finset (Finset α)} :
    Part3.IsTree A T ↔ Part4.IsTree A T := by
  constructor
  · intro hT
    induction hT with
    | leaf a => exact Part4.IsTree.leaf a
    | node A A' A'' T' T'' _ hDisj hU hEq _ _ ih1 ih2 =>
      exact Part4.IsTree.node hDisj hU hEq ih1 ih2
  · intro hT
    induction hT with
    | leaf x => exact Part3.IsTree.leaf x
    | node hdisj hunion hcard hT' hT'' ih1 ih2 =>
      rename_i A A' A'' T' T''
      have h1 : 0 < A'.card := hT'.nonempty.card_pos
      have h2 : 0 < A''.card := hT''.nonempty.card_pos
      have hA2 : 2 ≤ A.card := by
        rw [← hunion, Finset.card_union_of_disjoint hdisj]
        omega
      exact Part3.IsTree.node A A' A'' T' T'' hA2 hdisj hunion hcard ih1 ih2

private lemma isGoodTree_iff_isGood {s : ℕ} (hs : 2 ≤ s)
    (v : Fin (2 ^ (s - 1)) → 𝔽₂ s) (hv_nonzero : ∀ i, v i ≠ 0)
    {T : Finset (Finset (Fin (2 ^ (s - 1))))}
    (hT : Part4.IsTree Finset.univ T) :
    Part3.IsGoodTree (bgsSys hs v hv_nonzero) T ↔
      Part4.IsGood (bgsFlagData hs v hv_nonzero) T := by
  constructor
  · intro h C hC C' hC' C'' hC'' hunion hdisj hcard
    have h1 := (hT.subset_and_nonempty C' hC').2.card_pos
    have h2 := (hT.subset_and_nonempty C'' hC'').2.card_pos
    have hC2 : 2 ≤ C.card := by
      rw [← hunion, Finset.card_union_of_disjoint hdisj]
      omega
    exact h C hC hC2 C' hC' C'' hC'' hdisj hunion hcard
  · intro h C hC _ C' hC' C'' hC'' hdisj hunion hcard
    exact h C hC C' hC' C'' hC'' hunion hdisj hcard

private noncomputable def bgsHeightPartition {s : ℕ} (hs : 2 ≤ s)
    (v : Fin (2 ^ (s - 1)) → 𝔽₂ s) (hv_nonzero : ∀ i, v i ≠ 0) :
    Part4.HeightPartition (bgsFlagData hs v hv_nonzero) (2 ^ (s - 2)) := by
  classical
  let M := 2 ^ (s - 1)
  let m := 2 ^ (s - 2)
  let F := bgsFlagData hs v hv_nonzero
  have hM_eq : M = 2 * m := by
    change 2 ^ (s - 1) = 2 * 2 ^ (s - 2)
    have hexp : s - 1 = (s - 2) + 1 := by omega
    rw [hexp, pow_succ']
  let r_fn : Fin M → Fin s × Fin M := fun i => (F.h i, i)
  let ord : LinearOrder (Fin M) :=
    LinearOrder.lift' (fun i : Fin M => toLex (r_fn i)) fun a b hab =>
      congrArg Prod.snd (toLex.injective hab)
  let σEquiv :=
    @Finset.orderIsoOfFin (Fin M) ord (Finset.univ : Finset (Fin M)) M
      (by simp : (Finset.univ : Finset (Fin M)).card = M)
  let σ : Fin M ≃ Fin M :=
    σEquiv.toEquiv.trans (Equiv.subtypeUnivEquiv Finset.mem_univ)
  have hσ_mono : ∀ a b : Fin M, a.1 ≤ b.1 → F.h (σ a) ≤ F.h (σ b) := by
    intro a b hab
    have hlex : toLex (r_fn (σ a)) ≤ toLex (r_fn (σ b)) :=
      @OrderIso.monotone _ _ _ (@Subtype.preorder _ ord.toPreorder _) σEquiv
        a b (Fin.le_def.mpr hab)
    rcases Prod.Lex.le_iff.mp hlex with hlt | ⟨heq, _⟩
    · exact le_of_lt hlt
    · exact le_of_eq heq
  have heven_fiber : ∀ j : Fin s, Even (Finset.univ.filter fun i : Fin M => F.h i = j).card :=
    fun j => Part2.even_height_count hs v hv_nonzero j
  have heven_lt : ∀ j : Fin s, Even (Finset.univ.filter fun i : Fin M => F.h i < j).card := by
    intro j
    have hpart : (Finset.univ.filter fun i : Fin M => F.h i < j) =
        (Finset.univ.filter fun k : Fin s => k < j).biUnion
          (fun k => Finset.univ.filter fun i : Fin M => F.h i = k) := by
      ext i; simp [Finset.mem_biUnion]
    rw [hpart, Finset.card_biUnion]
    · exact Finset.even_sum _ fun k _ => heven_fiber k
    · intro k₁ _ k₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro i hi₁ hi₂
      simp only [Finset.mem_filter] at hi₁ hi₂
      exact hne (hi₁.2.symm.trans hi₂.2)
  have heven_le : ∀ j : Fin s, Even (Finset.univ.filter fun i : Fin M => F.h i ≤ j).card := by
    intro j
    have hpart : (Finset.univ.filter fun i : Fin M => F.h i ≤ j) =
        (Finset.univ.filter fun i : Fin M => F.h i < j) ∪
          (Finset.univ.filter fun i : Fin M => F.h i = j) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
      exact le_iff_lt_or_eq
    rw [hpart, Finset.card_union_of_disjoint]
    · exact (heven_lt j).add (heven_fiber j)
    · rw [Finset.disjoint_left]
      intro i hi₁ hi₂
      simp only [Finset.mem_filter] at hi₁ hi₂
      omega
  have hlt_iff : ∀ (j : Fin s) (k : Fin M),
      F.h (σ k) < j ↔ k.1 < (Finset.univ.filter fun i : Fin M => F.h i < j).card := by
    intro j k
    let S := Finset.univ.filter fun i : Fin M => F.h i < j
    have hmap : S = (Finset.univ.filter fun a : Fin M => F.h (σ a) < j).map σ.toEmbedding := by
      ext i
      simp only [S, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Equiv.toEmbedding_apply]
      constructor
      · intro hi; exact ⟨σ.symm i, by simpa using hi, by simp⟩
      · rintro ⟨a, ha, rfl⟩; exact ha
    have hdown : ∀ a b : Fin M, a ≤ b → F.h (σ b) < j → F.h (σ a) < j :=
      fun a b hab hb => lt_of_le_of_lt (hσ_mono a b hab) hb
    have hfilt : (Finset.univ.filter fun a : Fin M => F.h (σ a) < j) =
        Finset.univ.filter fun a : Fin M => a.1 < S.card := by
      have hcard_eq : (Finset.univ.filter fun a : Fin M => F.h (σ a) < j).card = S.card := by
        rw [hmap, Finset.card_map]
      ext a
      by_cases ha : F.h (σ a) < j
      · have hsub : Finset.Iic a ⊆ Finset.univ.filter fun b : Fin M => F.h (σ b) < j := by
          intro b hb
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ b, hdown b a (Finset.mem_Iic.mp hb) ha⟩
        have hle_card : a.1 + 1 ≤ S.card := by
          rw [← hcard_eq, ← Fin.card_Iic a]
          exact Finset.card_le_card hsub
        simp [ha, show a.1 < S.card by omega]
      · have hsub : (Finset.univ.filter fun b : Fin M => F.h (σ b) < j) ⊆ Finset.Iio a := by
          intro b hb
          rw [Finset.mem_Iio]
          by_contra hnot
          exact ha (hdown a b (Fin.le_def.mpr (Nat.le_of_not_lt hnot))
            (Finset.mem_filter.mp hb).2)
        have hlt_card : S.card ≤ a.1 := by
          rw [← hcard_eq, ← Fin.card_Iio a]
          exact Finset.card_le_card hsub
        simp [ha, show ¬ a.1 < S.card by omega]
    have := congrArg (fun T : Finset (Fin M) => k ∈ T) hfilt
    simpa [Finset.mem_filter] using this
  have hsame : ∀ r : Fin m,
      F.h (σ ⟨2 * r.1, by omega⟩) = F.h (σ ⟨2 * r.1 + 1, by omega⟩) := by
    intro r
    set j := F.h (σ ⟨2 * r.1, by omega⟩)
    set k₁ : Fin M := ⟨2 * r.1, by omega⟩
    set k₂ : Fin M := ⟨2 * r.1 + 1, by omega⟩
    have hle : j ≤ F.h (σ k₂) := hσ_mono k₁ k₂ (by simp [k₁, k₂])
    apply le_antisymm hle
    by_contra hlt
    -- `j < F.h (σ k₂)`, so `¬ F.h (σ k₂) < j` and actually `F.h (σ k₁) < F.h (σ k₂)`.
    -- Let `j₂ := F.h (σ k₂)`. Then `F.h (σ k₁) < j₂`, so `k₁.1 < countLt j₂`.
    -- Since `countLt j₂` is even, `2 * r.1 < 2 * a` implies `2 * r.1 + 1 < 2 * a`,
    -- so `k₂.1 < countLt j₂`, hence `F.h (σ k₂) < j₂`, contradiction!
    have h1 : F.h (σ k₁) < F.h (σ k₂) := not_le.mp hlt
    rw [hlt_iff (F.h (σ k₂)) k₁] at h1
    rcases heven_lt (F.h (σ k₂)) with ⟨a, ha⟩
    rw [ha] at h1
    have h2 : k₂.1 < (Finset.univ.filter fun i : Fin M => F.h i < F.h (σ k₂)).card := by
      rw [ha]
      simp only [k₁, k₂] at h1 ⊢
      omega
    rw [← hlt_iff (F.h (σ k₂)) k₂] at h2
    exact lt_irrefl _ h2
  refine
    { P := fun r => {σ ⟨2 * r.1, by omega⟩, σ ⟨2 * r.1 + 1, by omega⟩}
      card_eq := fun r => by
        rw [Finset.card_pair]
        intro heq
        have := congrArg Fin.val (σ.injective heq)
        simp at this
      disj := fun r₁ r₂ hne => by
        dsimp only
        rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx₁ hx₂
        rcases hx₁ with rfl | rfl <;> rcases hx₂ with h | h <;>
          have := congrArg Fin.val (σ.injective h) <;> simp at this <;>
          exact hne (Fin.ext (by omega))
      cover := fun x => by
        let k := σ.symm x
        have hk2 : k.1 < 2 * m := hM_eq ▸ k.isLt
        refine ⟨⟨k.1 / 2, by omega⟩, ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_cases hev : k.1 % 2 = 0
        · left
          have hk : (⟨2 * (k.1 / 2), by omega⟩ : Fin M) = k := Fin.ext (by simp; omega)
          rw [hk]; simp [k]
        · right
          have hk : (⟨2 * (k.1 / 2) + 1, by omega⟩ : Fin M) = k := Fin.ext (by simp; omega)
          rw [hk]; simp [k]
      same_height := fun r x hx y hy => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · rfl
        · exact hsame r
        · exact (hsame r).symm
        · rfl
      mono_height := fun r₁ r₂ hr x hx y hy => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases eq_or_lt_of_le hr with rfl | hlt
        · rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
          · rfl
          · exact le_of_eq (hsame r₁)
          · exact le_of_eq (hsame r₁).symm
          · rfl
        · have hlt' : r₁.1 < r₂.1 := hlt
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
          · exact hσ_mono _ _ (by simp; omega)
          · exact hσ_mono _ _ (by simp; omega)
          · exact hσ_mono _ _ (by simp; omega)
          · exact hσ_mono _ _ (by simp; omega) }

private lemma sum_equiv_eq_sum_orderings {s M : ℕ}
    (J0 : Matrix (𝔽₂ s) (𝔽₂ s) ℚ) (v : Fin M → 𝔽₂ s)
    (η : Fin M → (𝔽₂ s →ₗ[ZMod 2] ZMod 2))
    (sys : Part3.SignedTransSystem (Fin M) (Matrix (𝔽₂ s) (𝔽₂ s) ℚ) (Part4.ClassVec s))
    (hB : ∀ i, sys.B i = Part1.B_mat J0 v η i) (S : Finset (Fin M)) :
    (∑ w : Fin S.card ≃ S,
      Matrix.trace (List.ofFn fun j : Fin S.card => Part1.B_mat J0 v η (w j)).prod) =
    ∑ w ∈ Part3.orderings S, Matrix.trace (Part3.wordProd sys w) := by
  classical
  refine Finset.sum_bij (fun (w : Fin S.card ≃ S) _ => List.ofFn fun j => (w j).1)
    ?_ ?_ ?_ ?_
  · intro w _
    rw [Part3.mem_orderings_iff]
    refine ⟨?_, ?_⟩
    · rw [List.nodup_ofFn]
      intro a b h
      exact w.injective (Subtype.ext h)
    · ext x
      simp only [List.mem_toFinset, List.mem_ofFn]
      constructor
      · rintro ⟨j, rfl⟩; exact (w j).2
      · intro hx; exact ⟨w.symm ⟨x, hx⟩, by simp⟩
  · intro w₁ _ w₂ _ h
    apply Equiv.ext
    intro j
    have hlen := congrArg (fun l => l[j.1]?) h
    have hval : (w₁ j).1 = (w₂ j).1 := by simpa [List.getElem?_ofFn] using hlen
    exact Subtype.ext hval
  · intro w hw
    rw [Part3.mem_orderings_iff] at hw
    have hlen : w.length = S.card := by
      rw [← hw.2, List.toFinset_card_of_nodup hw.1]
    let f : Fin S.card → S := fun j =>
      ⟨w[j.1]'(by omega), hw.2 ▸ List.mem_toFinset.mpr (List.getElem_mem _)⟩
    have hf_inj : Function.Injective f := by
      intro a b hab
      have := hw.1.getElem_inj_iff.mp (congrArg Subtype.val hab)
      exact Fin.ext this
    have hf_bij : Function.Bijective f :=
      (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by simp⟩
    refine ⟨Equiv.ofBijective f hf_bij, Finset.mem_univ _, ?_⟩
    apply List.ext_getElem (by simp [hlen])
    intro i hi₁ hi₂
    simp [f]
  · intro w _
    congr 1
    simp [Part3.wordProd, List.map_ofFn, Function.comp_def, hB]

theorem prove_bgs (s : ℕ) (hs : 2 ≤ s)
    (v : Fin (2 ^ (s - 1)) → 𝔽₂ s)
    (hv_nonzero : ∀ i, v i ≠ 0)
    (hv_sum : ∑ i, v i = 0) :
    ∃ e : Fin (2 ^ (s - 1)) × Fin 2 ≃ 𝔽₂ s,
      ∀ i, e (i, 0) + e (i, 1) = v i := by
  classical
  let M := 2 ^ (s - 1)
  let : LinearOrder (𝔽₂ s) :=
    LinearOrder.lift' (Fintype.equivFin (𝔽₂ s)) (Fintype.equivFin (𝔽₂ s)).injective
  have hcard : Fintype.card (𝔽₂ s) = 2 * M := by
    simp only [M, Fintype.card_fun, Fintype.card_fin, ZMod.card]
    have hexp : s = (s - 1) + 1 := by omega
    conv_lhs => rw [hexp, pow_succ']
  have heven : Even (Fintype.card (𝔽₂ s)) := ⟨M, by omega⟩
  let s_last : Fin s := ⟨s - 1, by omega⟩
  let e_s := Part2.adaptedBasis hs v hv_nonzero s_last
  let e_s_dual := Part2.adaptedDual hs v hv_nonzero s_last
  let η : Fin M → (𝔽₂ s →ₗ[ZMod 2] ZMod 2) := fun i =>
    Part2.adaptedDual hs v hv_nonzero (Part2.height hs v hv_nonzero (v i) (hv_nonzero i))
  let J0 : Matrix (𝔽₂ s) (𝔽₂ s) ℚ := Part1.W e_s e_s_dual
  have hes : e_s_dual e_s = 1 := by
    simp [e_s_dual, e_s, Part2.adaptedDual, Module.Basis.coord_apply]
  have he_s_ne : e_s ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hes
    exact zero_ne_one hes
  have hdiag : ∀ x, J0 x x = 0 := Part1.W_diag_zero he_s_ne e_s_dual
  have hskew : ∀ x y, J0 x y = -J0 y x := Part1.W_skew hes
  have hsq : J0 * J0 = -1 := Part1.J0_sq_eq_neg_one hes
  have hη : ∀ i, η i (v i) = 1 :=
    fun i => Part2.adaptedDual_height hs v hv_nonzero (v i) (hv_nonzero i)
  let Fpoly := Part1.certPoly J0 v η
  have hF0 : Fpoly.coeff ∅ = 1 := Part1.certificate_empty hdiag hskew hsq heven v η
  let Lpoly := Part1.SquarefreePoly.log1p (Fpoly - 1)
  have hpart := Part1.SquarefreePoly.partition_expansion hF0
  let sys := bgsSys hs v hv_nonzero
  let tr : Matrix (𝔽₂ s) (𝔽₂ s) ℚ →+ ℚ :=
    { toFun := Matrix.trace
      map_zero' := Matrix.trace_zero (𝔽₂ s) ℚ
      map_add' := Matrix.trace_add }
  have hL_eq : ∀ S : Finset (Fin M), 1 ≤ S.card →
      Lpoly.coeff S = ((-1 : ℚ) ^ (S.card - 1) / (2 * S.card)) *
        ∑ w ∈ Part3.orderings S, tr (Part3.wordProd sys w) := by
    intro S hS
    rw [Part1.trace_formula hdiag hskew hsq heven hv_nonzero hη S hS]
    congr 1
    exact sum_equiv_eq_sum_orderings J0 v η sys (fun _ => rfl) S
  have htr_st : ∀ κ X, sys.isSignedTrans κ X →
      tr X = 0 ∨ tr X = (2 : ℚ) ^ s ∨ tr X = -((2 : ℚ) ^ s) := by
    rintro κ X ⟨c, hc, rfl⟩
    dsimp only [tr]
    simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [Matrix.trace_smul, smul_eq_mul, Part2.W_trace]
    split_ifs
    · rcases hc with rfl | rfl <;> simp
    · left; simp
  have htr_one : tr 1 = (2 : ℚ) ^ s := by
    dsimp only [tr]
    simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    simp [Matrix.trace_one, ZMod.card]
  have hzero : ∀ {X : Matrix (𝔽₂ s) (𝔽₂ s) ℚ},
      sys.isSignedTrans 0 X → X = 1 ∨ X = -1 := by
    rintro X ⟨c, hc, rfl⟩
    have hW0 : Part2.W s (0 : Part4.ClassVec s).1 (0 : Part4.ClassVec s).2 = 1 :=
      Part2.W_zero s
    rw [hW0]
    rcases hc with rfl | rfl <;> [left; right] <;> simp
  have hclass : Part3.classSum sys Finset.univ = 0 := by
    simp only [Part3.classSum, sys, bgsSys]
    have hM_even : Even M := ⟨2 ^ (s - 2), by
      dsimp only [M]
      have hexp : s - 1 = (s - 2) + 1 := by omega
      rw [hexp, pow_succ']; ring⟩
    rcases hM_even with ⟨k, hk⟩
    have h2v : ∀ x : 𝔽₂ s, (2 * k) • x = 0 := by
      intro x
      have hx : x + x = 0 := by ext j; simp [CharTwo.add_self_eq_zero]
      rw [mul_comm 2 k, mul_smul, two_smul, hx, smul_zero]
    have h2f : ∀ f : 𝔽₂ s →ₗ[ZMod 2] ZMod 2, (2 * k) • f = 0 := by
      intro f
      have hf : f + f = 0 := by ext y; simp [CharTwo.add_self_eq_zero]
      rw [mul_comm 2 k, mul_smul, two_smul, hf, smul_zero]
    ext1
    · simp only [Prod.fst_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, Prod.fst_zero, hv_sum, add_zero]
      rw [show (2 ^ (s - 1) : ℕ) = 2 * k by dsimp only [M] at hk; omega]
      exact h2v _
    · simp only [Prod.snd_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, Prod.snd_zero, Part2.adaptedDual_sum_eq_zero hs v hv_nonzero, add_zero]
      rw [show (2 ^ (s - 1) : ℕ) = 2 * k by dsimp only [M] at hk; omega]
      exact h2f _
  have hodd_parity : Odd (Fintype.card
      {T : Finset (Finset (Fin M)) // Part4.IsTree Finset.univ T ∧
        Part4.IsGood (bgsFlagData hs v hv_nonzero) T}) :=
    Part4.prop_parity (bgsFlagData hs v hv_nonzero) (bgsHeightPartition hs v hv_nonzero)
  have hodd_trees : Odd ((Part3.allTrees (Finset.univ : Finset (Fin M))).filter
      (Part3.IsGoodTree sys)).card := by
    have hcard_eq : ((Part3.allTrees (Finset.univ : Finset (Fin M))).filter
        (Part3.IsGoodTree sys)).card =
        Fintype.card {T : Finset (Finset (Fin M)) // Part4.IsTree Finset.univ T ∧
          Part4.IsGood (bgsFlagData hs v hv_nonzero) T} := by
      rw [← Fintype.card_coe]
      apply Fintype.card_congr
      refine
        { toFun := fun ⟨T, hT⟩ => by
            have hT' := Finset.mem_filter.mp hT
            have hIsTree3 := (Part3.mem_allTrees_iff ⟨s - 1, by simp [M]⟩).mp hT'.1
            have hIsTree4 := part3IsTree_iff_part4IsTree.mp hIsTree3
            exact ⟨T, hIsTree4, (isGoodTree_iff_isGood hs v hv_nonzero hIsTree4).mp hT'.2⟩
          invFun := fun ⟨T, hT, hgood⟩ =>
            ⟨T, Finset.mem_filter.mpr
              ⟨(Part3.mem_allTrees_iff ⟨s - 1, by simp [M]⟩).mpr
                 (part3IsTree_iff_part4IsTree.mpr hT),
               (isGoodTree_iff_isGood hs v hv_nonzero hT).mpr hgood⟩⟩
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun ⟨_, _, _⟩ => rfl }
    rwa [hcard_eq]
  have hfull := Part3.full_label_set_valuation sys tr s (by omega) htr_one hzero
    (Finset.univ : Finset (Fin M)) (by simp [M]) hclass hodd_trees
  dsimp only at hfull
  rw [← hL_eq Finset.univ (by simp [M]; exact Nat.one_le_pow _ 2 (by omega))] at hfull
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hval_univ : padicValRat 2 (Lpoly.coeff Finset.univ) = (M - 1 : ℤ) := by
    simpa [M] using hfull.2
  have hne_univ : Lpoly.coeff Finset.univ ≠ 0 := hfull.1
  have hproper : ∀ S : Finset (Fin M), 1 ≤ S.card → S.card < M →
      Lpoly.coeff S = 0 ∨ (S.card : ℤ) ≤ padicValRat 2 (Lpoly.coeff S) := by
    intro S hS_pos hS_lt
    rw [hL_eq S hS_pos]
    exact Part3.proper_label_set_valuation sys tr s hs htr_st S hS_pos hS_lt
  -- Now show `Fpoly.coeff Finset.univ ≠ 0` using 2-adic valuation on `hpart`!
  let π₀ : Finpartition (Finset.univ : Finset (Fin M)) :=
    Finpartition.indiscrete Finset.univ_nonempty.ne_empty
  have hπ₀_val : ∏ S ∈ π₀.parts, Lpoly.coeff S = Lpoly.coeff Finset.univ := by
    simp [π₀, Finpartition.indiscrete_parts]
  have hother_ge : ∀ π : Finpartition (Finset.univ : Finset (Fin M)), π ≠ π₀ →
      (∏ S ∈ π.parts, Lpoly.coeff S) = 0 ∨
        (M : ℤ) ≤ padicValRat 2 (∏ S ∈ π.parts, Lpoly.coeff S) := by
    intro π hne
    by_cases hzero_part : ∃ S ∈ π.parts, Lpoly.coeff S = 0
    · left
      rcases hzero_part with ⟨S, hS, hS0⟩
      exact Finset.prod_eq_zero hS hS0
    · right
      push Not at hzero_part
      have hcard_lt : ∀ S ∈ π.parts, S.card < M := by
        intro S hS
        have hle := Finset.card_le_univ S
        rcases eq_or_lt_of_le (show S.card ≤ M by simpa using hle) with h | h
        · exfalso
          apply hne
          have hSuniv : S = Finset.univ := Finset.eq_univ_of_card S (by simpa using h)
          ext T
          simp only [π₀, Finpartition.indiscrete_parts, Finset.mem_singleton]
          constructor
          · intro hT
            by_contra hTne
            have hdisj : Disjoint T Finset.univ := by
              rw [← hSuniv]
              exact π.disjoint hT hS (fun hTS => hTne (hTS ▸ hSuniv))
            rw [Finset.disjoint_left] at hdisj
            exact π.ne_bot hT
              (Finset.eq_empty_iff_forall_notMem.mpr fun x hx => hdisj hx (Finset.mem_univ x))
          · rintro rfl; exact hSuniv ▸ hS
        · exact h
      have hval_S : ∀ S ∈ π.parts, (S.card : ℤ) ≤ padicValRat 2 (Lpoly.coeff S) := by
        intro S hS
        have hpos : 1 ≤ S.card :=
          Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (π.ne_bot hS))
        rcases hproper S hpos (hcard_lt S hS) with h0 | hval
        · exact absurd h0 (hzero_part S hS)
        · exact hval
      have hprod_aux : ∀ Q : Finset (Finset (Fin M)),
          (∀ S ∈ Q, Lpoly.coeff S ≠ 0) →
          padicValRat 2 (∏ S ∈ Q, Lpoly.coeff S) =
            ∑ S ∈ Q, padicValRat 2 (Lpoly.coeff S) := by
        intro Q hQ
        induction Q using Finset.induction with
        | empty => simp
        | @insert S P hS ih =>
          rw [Finset.prod_insert hS, Finset.sum_insert hS, padicValRat.mul]
          · rw [ih (fun T hT => hQ T (Finset.mem_insert_of_mem hT))]
          · exact hQ S (Finset.mem_insert_self _ _)
          · exact Finset.prod_ne_zero_iff.mpr fun T hT => hQ T (Finset.mem_insert_of_mem hT)
      have hprod_val := hprod_aux π.parts hzero_part
      rw [hprod_val]
      have hsum_card : ∑ S ∈ π.parts, (S.card : ℤ) = (M : ℤ) := by
        norm_cast
        simpa [M] using π.sum_card_parts
      calc (M : ℤ) = ∑ S ∈ π.parts, (S.card : ℤ) := hsum_card.symm
        _ ≤ ∑ S ∈ π.parts, padicValRat 2 (Lpoly.coeff S) :=
          Finset.sum_le_sum fun S hS => hval_S S hS
  -- Combine π₀ with the rest of the partitions!
  let rest := ∑ π ∈ Finset.univ.erase π₀, ∏ S ∈ π.parts, Lpoly.coeff S
  have hF_split : Fpoly.coeff Finset.univ = Lpoly.coeff Finset.univ + rest := by
    rw [hpart, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ π₀), hπ₀_val]
  have hF_ne : Fpoly.coeff Finset.univ ≠ 0 := by
    intro h0
    have hrest_eq : rest = -(Lpoly.coeff Finset.univ) := by linarith
    have hrest_ne : rest ≠ 0 := by rw [hrest_eq]; exact neg_ne_zero.mpr hne_univ
    have hrest_val : padicValRat 2 rest = (M - 1 : ℤ) := by
      rw [hrest_eq, padicValRat.neg, hval_univ]
    -- On the other hand, every nonzero term in `rest` has `padicValRat 2 ≥ M`,
    -- so `rest` is divisible by `2^M` in `ℤ_(2)`!
    have hsum_ge : ∀ (P : Finset (Finpartition (Finset.univ : Finset (Fin M)))),
        (∀ π ∈ P, π ≠ π₀) →
        (∑ π ∈ P, ∏ S ∈ π.parts, Lpoly.coeff S) = 0 ∨
          (M : ℤ) ≤ padicValRat 2 (∑ π ∈ P, ∏ S ∈ π.parts, Lpoly.coeff S) := by
      intro P hP
      induction P using Finset.induction with
      | empty => left; simp
      | @insert π P hπ ih =>
        rw [Finset.sum_insert hπ]
        rcases hother_ge π (hP π (Finset.mem_insert_self _ _)) with h1 | hv1
        · rw [h1, zero_add]
          exact ih fun π' hπ' => hP π' (Finset.mem_insert_of_mem hπ')
        · rcases ih (fun π' hπ' => hP π' (Finset.mem_insert_of_mem hπ')) with h2 | hv2
          · rw [h2, add_zero]; right; exact hv1
          · by_cases hsum0 : (∏ S ∈ π.parts, Lpoly.coeff S) +
                ∑ π' ∈ P, ∏ S ∈ π'.parts, Lpoly.coeff S = 0
            · left; exact hsum0
            · right
              exact le_trans (le_min hv1 hv2) (padicValRat.min_le_padicValRat_add hsum0)
    rcases hsum_ge (Finset.univ.erase π₀) (fun _ h => (Finset.mem_erase.mp h).1) with h0' | hv
    · exact hrest_ne h0'
    · dsimp only [rest] at hrest_val
      rw [hrest_val] at hv
      omega
  exact Part1.certificate_realization hcard J0 v η hF_ne

end Bridge

end BalisterGyoriSchelpHelpers

@[expose] public section

/--
The **Balister–Győri–Schelp conjecture** ([Conjecture 1](https://arxiv.org/pdf/2607.08630#page=6)):
for $s \ge 2$, every zero-sum list of $2^{s-1}$ nonzero vectors in $\mathbb{F}_2^s$ is the
prescribed-difference profile of a perfect matching of $\mathbb{F}_2^s$.

The equivalence $e$ indexes the two endpoints of each pair and ensures that the pairs are disjoint
and exhaust the ambient vector space.
-/
@[category research solved, AMS 5]
theorem balister_gyori_schelp_conjecture (s : ℕ) (hs : 2 ≤ s)
    (v : Fin (2 ^ (s - 1)) → 𝔽₂ s)
    (hv_nonzero : ∀ i, v i ≠ 0)
    (hv_sum : ∑ i, v i = 0) :
    ∃ e : Fin (2 ^ (s - 1)) × Fin 2 ≃ 𝔽₂ s,
      ∀ i, e (i, 0) + e (i, 1) = v i := by
  exact Bridge.prove_bgs s hs v hv_nonzero hv_sum

end

end Arxiv.«2607.08630»
