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

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Leftover Hash Lemma

This file formalizes the Strong Leftover Hash Lemma (Impagliazzo, Levin, and Luby 1989;
Håstad, Impagliazzo, Levin, and Luby 1999) on finite probability distributions without
`MeasureTheory`:

1. `collisionProb_hashJoint_le`: For any `δ`-almost universal hash family `h : H → X → Y`
   and source distribution `p` on `X`, the joint collision probability satisfies
   `Coll(S, h(S, X)) ≤ (Coll(p) + δ) / |H|`.
2. `l2_dist_uniform_eq`: Exact L₂-to-collision identity
   `∑ z, (q z - 1 / |Ω|)^2 = Coll(q) - 1 / |Ω|`.
3. `leftover_hash_lemma_sq` & `leftover_hash_lemma`: For any 2-universal hash family
   (`δ = |Y|⁻¹`),
   `4 * Δ((S, h(S, X)), U_{H × Y})^2 ≤ |Y| * Coll(p)` and
   `Δ((S, h(S, X)), U_{H × Y}) ≤ (1/2) * √(|Y| * Coll(p))`.
4. `leftover_hash_lemma_minEntropy`: Min-entropy corollary when `∀ x, p x ≤ 2^{-k}`.
5. `linearHash_isUniversal`: Proof that `𝔽₂`-linear matrix hashing `h(A, x) = A *ᵥ x`
   from `𝔽₂ⁿ` to `𝔽₂ᵐ` is `2^{-m}`-universal.

*References:*
- Russell Impagliazzo, Leonid A. Levin, and Michael Luby. *Pseudo-random generation from
  one-way functions*. STOC 1989, pp. 12–24.
- Johan Håstad, Russell Impagliazzo, Leonid A. Levin, and Michael Luby. *A pseudorandom
  generator from any one-way function*. SIAM Journal on Computing, 28(4):1364–1396, 1999.
-/

@[expose] public section

namespace ComplexityTheory

section LeftoverHash

/-- A finite probability distribution on `α` (no `MeasureTheory` overhead). -/
structure FinDist (α : Type*) [Fintype α] where
  /-- Point mass function. -/
  prob : α → ℝ
  /-- Every probability is nonnegative. -/
  nonneg : ∀ a, 0 ≤ prob a
  /-- Total probability equals `1`. -/
  sum_eq_one : ∑ a : α, prob a = 1

/-- Uniform distribution on a nonempty finite type `α`. -/
noncomputable def FinDist.uniform (α : Type*) [Fintype α] [Nonempty α] : FinDist α where
  prob := fun _ => (Fintype.card α : ℝ)⁻¹
  nonneg := fun _ => by positivity
  sum_eq_one := by
    have hne : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp [hne]

/-- Collision probability `Coll(p) = ∑ a, p(a)^2`. -/
def FinDist.collisionProb {α : Type*} [Fintype α] (p : FinDist α) : ℝ :=
  ∑ a : α, (p.prob a) ^ 2

lemma FinDist.collisionProb_nonneg {α : Type*} [Fintype α] (p : FinDist α) :
    0 ≤ p.collisionProb :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Total variation (statistical) distance `Δ(p, q) = (1/2) ∑ |p(a) - q(a)|`. -/
noncomputable def FinDist.statDist {α : Type*} [Fintype α] (p q : FinDist α) : ℝ :=
  (1 / 2 : ℝ) * ∑ a : α, |p.prob a - q.prob a|

lemma FinDist.statDist_nonneg {α : Type*} [Fintype α] (p q : FinDist α) :
    0 ≤ p.statDist q :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => abs_nonneg _)

/-- A hash family `h : H → X → Y` on a nonempty finite seed type `H` is `δ`-almost universal if
distinct inputs collide with probability at most `δ` over a uniform seed `s : H`. Setting
`δ = (card Y)⁻¹` yields 2-universal hashing (Carter–Wegman 1979). -/
def IsAlmostUniversal {H X Y : Type*} [Fintype H] [Nonempty H] [DecidableEq Y]
    (h : H → X → Y) (δ : ℝ) : Prop :=
  ∀ x₁ x₂ : X, x₁ ≠ x₂ →
    ((Finset.univ.filter fun s : H => h s x₁ = h s x₂).card : ℝ) / (Fintype.card H : ℝ) ≤ δ

/-- Joint distribution `(S, h(S, X))` on `H × Y` for uniform seed `S : H` and `X ~ p`. -/
noncomputable def FinDist.hashJoint {H X Y : Type*} [Fintype H] [Fintype X] [Fintype Y]
    [Nonempty H] [DecidableEq Y] (h : H → X → Y) (p : FinDist X) : FinDist (H × Y) where
  prob := fun z =>
    (Fintype.card H : ℝ)⁻¹ * ∑ x ∈ Finset.univ.filter (fun x => h z.1 x = z.2), p.prob x
  nonneg := fun z =>
    mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => p.nonneg x)
  sum_eq_one := by
    rw [Fintype.sum_prod_type]
    have hinner : ∀ s : H,
        ∑ y : Y, (Fintype.card H : ℝ)⁻¹ *
          ∑ x ∈ Finset.univ.filter (fun x => h s x = y), p.prob x =
          (Fintype.card H : ℝ)⁻¹ := by
      intro s
      rw [← Finset.mul_sum]
      have hfib : ∑ y : Y, ∑ x ∈ Finset.univ.filter (fun x => h s x = y), p.prob x =
          ∑ x : X, p.prob x :=
        Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
      rw [hfib, p.sum_eq_one, mul_one]
    simp_rw [hinner]
    have hne : (Fintype.card H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp [hne]

/-- **Step 1 (Collision Probability Bound):**
For a `δ`-almost universal hash family `h : H → X → Y`,
`Coll(S, h(S, X)) ≤ (Coll(p) + δ) / |H|`. -/
theorem collisionProb_hashJoint_le {H X Y : Type*} [Fintype H] [Fintype X] [Fintype Y]
    [Nonempty H] [DecidableEq X] [DecidableEq Y]
    (h : H → X → Y) {δ : ℝ} (hδ : 0 ≤ δ) (hAU : IsAlmostUniversal h δ) (p : FinDist X) :
    (p.hashJoint h).collisionProb ≤ (Fintype.card H : ℝ)⁻¹ * (p.collisionProb + δ) := by
  have hH_pos : (0 : ℝ) < (Fintype.card H : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hH_ne : (Fintype.card H : ℝ) ≠ 0 := ne_of_gt hH_pos
  -- Rewrite `Coll(hashJoint)` by expanding squares and collapsing the sum over `y : Y`.
  have hcoll_eq :
      (p.hashJoint h).collisionProb =
        ((Fintype.card H : ℝ)⁻¹) ^ 2 *
          ∑ x₁ : X, ∑ x₂ : X,
            p.prob x₁ * p.prob x₂ *
              ((Finset.univ.filter fun s : H => h s x₁ = h s x₂).card : ℝ) := by
    unfold FinDist.collisionProb FinDist.hashJoint
    simp only [mul_pow]
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum]
    congr 1
    have hinner : ∀ s : H,
        ∑ y : Y, (∑ x ∈ Finset.univ.filter (fun x => h s x = y), p.prob x) ^ 2 =
          ∑ x₁ : X, ∑ x₂ : X, if h s x₁ = h s x₂ then p.prob x₁ * p.prob x₂ else 0 := by
      intro s
      have hsq : ∀ y : Y,
          (∑ x ∈ Finset.univ.filter (fun x => h s x = y), p.prob x) ^ 2 =
            ∑ x₁ : X, ∑ x₂ : X,
              if h s x₁ = y ∧ h s x₂ = y then p.prob x₁ * p.prob x₂ else 0 := by
        intro y
        rw [sq, Finset.sum_mul]
        simp_rw [Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun x₁ _ => ?_
        by_cases h1 : h s x₁ = y
        · simp [h1]
        · simp [h1]
      simp_rw [hsq]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x₂ _ => ?_
      by_cases h12 : h s x₁ = h s x₂
      · rw [if_pos h12]
        rw [Finset.sum_eq_single (h s x₁)]
        · simp [h12]
        · intro y _ hy
          rw [if_neg]
          intro hc
          exact hy hc.1.symm
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · rw [if_neg h12]
        refine Finset.sum_eq_zero fun y _ => ?_
        rw [if_neg]
        intro hc
        exact h12 (hc.1.trans hc.2.symm)
    simp_rw [hinner]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x₂ _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  -- Bound the double sum by splitting `x₁ = x₂` vs `x₁ ≠ x₂`.
  have hbound :
      ∑ x₁ : X, ∑ x₂ : X,
        p.prob x₁ * p.prob x₂ *
          ((Finset.univ.filter fun s : H => h s x₁ = h s x₂).card : ℝ) ≤
        (Fintype.card H : ℝ) * (p.collisionProb + δ) := by
    have hsplit : ∀ x₁ : X,
        ∑ x₂ : X,
          p.prob x₁ * p.prob x₂ *
            ((Finset.univ.filter fun s : H => h s x₁ = h s x₂).card : ℝ) ≤
          (p.prob x₁) ^ 2 * (Fintype.card H : ℝ) +
            ∑ x₂ : X, p.prob x₁ * p.prob x₂ * (δ * (Fintype.card H : ℝ)) := by
      intro x₁
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x₁)]
      have hdiag :
          p.prob x₁ * p.prob x₁ *
            ((Finset.univ.filter fun s : H => h s x₁ = h s x₁).card : ℝ) =
            (p.prob x₁) ^ 2 * (Fintype.card H : ℝ) := by
        simp [sq]
      rw [hdiag]
      refine add_le_add (le_refl _) ?_
      have hoff :
          ∑ x₂ ∈ Finset.univ.erase x₁,
            p.prob x₁ * p.prob x₂ *
              ((Finset.univ.filter fun s : H => h s x₁ = h s x₂).card : ℝ) ≤
            ∑ x₂ ∈ Finset.univ.erase x₁,
              p.prob x₁ * p.prob x₂ * (δ * (Fintype.card H : ℝ)) := by
        refine Finset.sum_le_sum fun x₂ hx₂ => ?_
        have hne : x₁ ≠ x₂ := (Finset.ne_of_mem_erase hx₂).symm
        have hcard_le :
            ((Finset.univ.filter fun s : H => h s x₁ = h s x₂).card : ℝ) ≤
              δ * (Fintype.card H : ℝ) := by
          have hdiv := hAU x₁ x₂ hne
          exact (div_le_iff₀ hH_pos).mp hdiv
        exact mul_le_mul_of_nonneg_left hcard_le (mul_nonneg (p.nonneg x₁) (p.nonneg x₂))
      refine hoff.trans ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset x₁ Finset.univ)
        (fun x₂ _ _ => mul_nonneg (mul_nonneg (p.nonneg x₁) (p.nonneg x₂))
          (mul_nonneg hδ (le_of_lt hH_pos)))
    have hsum_le := Finset.sum_le_sum fun x₁ (_ : x₁ ∈ Finset.univ) => hsplit x₁
    rw [Finset.sum_add_distrib, ← Finset.sum_mul] at hsum_le
    have hdouble :
        ∑ x₁ : X, ∑ x₂ : X, p.prob x₁ * p.prob x₂ * (δ * (Fintype.card H : ℝ)) =
          δ * (Fintype.card H : ℝ) := by
      simp_rw [← Finset.sum_mul, ← Finset.mul_sum, p.sum_eq_one, mul_one, p.sum_eq_one, one_mul]
    rw [hdouble] at hsum_le
    calc
      ∑ x₁ : X, ∑ x₂ : X,
          p.prob x₁ * p.prob x₂ *
            ((Finset.univ.filter fun s : H => h s x₁ = h s x₂).card : ℝ)
          ≤ p.collisionProb * (Fintype.card H : ℝ) + δ * (Fintype.card H : ℝ) := hsum_le
      _ = (Fintype.card H : ℝ) * (p.collisionProb + δ) := by ring
  rw [hcoll_eq]
  calc
    ((Fintype.card H : ℝ)⁻¹) ^ 2 *
        ∑ x₁ : X, ∑ x₂ : X,
          p.prob x₁ * p.prob x₂ *
            ((Finset.univ.filter fun s : H => h s x₁ = h s x₂).card : ℝ)
        ≤ ((Fintype.card H : ℝ)⁻¹) ^ 2 * ((Fintype.card H : ℝ) * (p.collisionProb + δ)) :=
          mul_le_mul_of_nonneg_left hbound (sq_nonneg _)
    _ = (Fintype.card H : ℝ)⁻¹ * (p.collisionProb + δ) := by
          field_simp [hH_ne]

/-- **Step 2 (Exact L₂-to-Collision Identity):**
`∑ z, (q(z) - 1 / |Ω|)^2 = Coll(q) - 1 / |Ω|`. -/
theorem l2_dist_uniform_eq {Ω : Type*} [Fintype Ω] [Nonempty Ω] (q : FinDist Ω) :
    ∑ z : Ω, (q.prob z - (FinDist.uniform Ω).prob z) ^ 2 =
      q.collisionProb - (Fintype.card Ω : ℝ)⁻¹ := by
  have hΩ_ne : (Fintype.card Ω : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  unfold FinDist.uniform FinDist.collisionProb
  simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    nsmul_eq_mul, Finset.card_univ]
  have hmid : ∑ z : Ω, 2 * q.prob z * (Fintype.card Ω : ℝ)⁻¹ = 2 * (Fintype.card Ω : ℝ)⁻¹ := by
    rw [← Finset.sum_mul, ← Finset.mul_sum, q.sum_eq_one, mul_one]
  rw [hmid]
  field_simp [hΩ_ne]
  ring

/-- **Strong Leftover Hash Lemma (Squared Form):**
For any 2-universal hash family `h : H → X → Y` (`δ = |Y|⁻¹`) and any source `p` on `X`,
`4 * Δ((S, h(S, X)), U_{H × Y})^2 ≤ |Y| * Coll(p)`. -/
theorem leftover_hash_lemma_sq {H X Y : Type*} [Fintype H] [Fintype X] [Fintype Y]
    [Nonempty H] [Nonempty Y] [DecidableEq X] [DecidableEq Y]
    (h : H → X → Y) (hUniv : IsAlmostUniversal h (Fintype.card Y : ℝ)⁻¹)
    (p : FinDist X) :
    4 * ((p.hashJoint h).statDist (FinDist.uniform (H × Y))) ^ 2 ≤
      (Fintype.card Y : ℝ) * p.collisionProb := by
  let q := p.hashJoint h
  let u := FinDist.uniform (H × Y)
  have hH_ne : (Fintype.card H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hY_ne : (Fintype.card Y : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hcs :
      (∑ z : H × Y, |q.prob z - u.prob z|) ^ 2 ≤
        (Fintype.card (H × Y) : ℝ) * ∑ z : H × Y, (q.prob z - u.prob z) ^ 2 := by
    have h1 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (H × Y)))
      (f := fun z => |q.prob z - u.prob z|)
    simpa [sq_abs] using h1
  have hl2 : ∑ z : H × Y, (q.prob z - u.prob z) ^ 2 =
      q.collisionProb - (Fintype.card (H × Y) : ℝ)⁻¹ :=
    l2_dist_uniform_eq q
  have hcoll := collisionProb_hashJoint_le h (by positivity) hUniv p
  have hcard_prod : (Fintype.card (H × Y) : ℝ) = (Fintype.card H : ℝ) * (Fintype.card Y : ℝ) := by
    rw [Fintype.card_prod, Nat.cast_mul]
  have hstat : 4 * (q.statDist u) ^ 2 = (∑ z : H × Y, |q.prob z - u.prob z|) ^ 2 := by
    unfold FinDist.statDist
    ring
  rw [hstat]
  calc
    (∑ z : H × Y, |q.prob z - u.prob z|) ^ 2
        ≤ (Fintype.card (H × Y) : ℝ) * (q.collisionProb - (Fintype.card (H × Y) : ℝ)⁻¹) := by
          rw [← hl2]; exact hcs
    _ ≤ (Fintype.card (H × Y) : ℝ) *
          ((Fintype.card H : ℝ)⁻¹ * (p.collisionProb + (Fintype.card Y : ℝ)⁻¹) -
            (Fintype.card (H × Y) : ℝ)⁻¹) := by
          refine mul_le_mul_of_nonneg_left (sub_le_sub_right hcoll _) (by positivity)
    _ = (Fintype.card Y : ℝ) * p.collisionProb := by
          rw [hcard_prod]
          field_simp [hH_ne, hY_ne]
          ring

/-- **Strong Leftover Hash Lemma (Impagliazzo–Levin–Luby 1989 / HILL 1999):**
For any 2-universal hash family `h : H → X → Y` (`δ = |Y|⁻¹`) and any source `p` on `X`,
`Δ((S, h(S, X)), U_{H × Y}) ≤ (1/2) * √(|Y| * Coll(p))`. -/
theorem leftover_hash_lemma {H X Y : Type*} [Fintype H] [Fintype X] [Fintype Y]
    [Nonempty H] [Nonempty Y] [DecidableEq X] [DecidableEq Y]
    (h : H → X → Y) (hUniv : IsAlmostUniversal h (Fintype.card Y : ℝ)⁻¹)
    (p : FinDist X) :
    (p.hashJoint h).statDist (FinDist.uniform (H × Y)) ≤
      (1 / 2 : ℝ) * Real.sqrt ((Fintype.card Y : ℝ) * p.collisionProb) := by
  have hsq := leftover_hash_lemma_sq h hUniv p
  have hle : (2 * (p.hashJoint h).statDist (FinDist.uniform (H × Y))) ^ 2 ≤
      (Fintype.card Y : ℝ) * p.collisionProb := by
    linarith
  have hsqrt := Real.le_sqrt_of_sq_le hle
  linarith

/-- **Min-Entropy Corollary of the Leftover Hash Lemma:**
If every element has probability at most `2^{-k}`, then `Coll(p) ≤ 2^{-k}` and
`Δ((S, h(S, X)), U_{H × {0,1}^m}) ≤ (1/2) * √(2^m * 2^{-k})`. -/
theorem leftover_hash_lemma_minEntropy {H X : Type*} [Fintype H] [Fintype X] [Nonempty H]
    [DecidableEq X] {m k : ℕ} (h : H → X → (Fin m → Bool))
    (hUniv : IsAlmostUniversal h ((2 : ℝ) ^ m)⁻¹)
    (p : FinDist X) (hmin : ∀ x, p.prob x ≤ ((2 : ℝ) ^ k)⁻¹) :
    (p.hashJoint h).statDist (FinDist.uniform (H × (Fin m → Bool))) ≤
      (1 / 2 : ℝ) * Real.sqrt ((2 : ℝ) ^ m * ((2 : ℝ) ^ k)⁻¹) := by
  have hcardY : (Fintype.card (Fin m → Bool) : ℝ) = (2 : ℝ) ^ m := by
    simp
  have hUniv' : IsAlmostUniversal h (Fintype.card (Fin m → Bool) : ℝ)⁻¹ := by
    rwa [hcardY]
  have hcoll : p.collisionProb ≤ ((2 : ℝ) ^ k)⁻¹ := by
    calc p.collisionProb
        = ∑ x : X, p.prob x * p.prob x := by
            unfold FinDist.collisionProb; simp [sq]
      _ ≤ ∑ x : X, p.prob x * ((2 : ℝ) ^ k)⁻¹ :=
            Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hmin x) (p.nonneg x)
      _ = ((2 : ℝ) ^ k)⁻¹ := by
            rw [← Finset.sum_mul, p.sum_eq_one, one_mul]
  have hbase := leftover_hash_lemma h hUniv' p
  rw [hcardY] at hbase
  refine hbase.trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hcoll (by positivity))

/-! ### Concrete 2-Universal Family: `𝔽₂`-Linear Matrix Hashing -/

private def addColLHL {n m : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2)) (j₀ : Fin n)
    (u : Fin m → ZMod 2) : Matrix (Fin m) (Fin n) (ZMod 2) :=
  fun i j => if j = j₀ then A i j + u i else A i j

private lemma addColLHL_addColLHL {n m : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2)) (j₀ : Fin n)
    (u v : Fin m → ZMod 2) :
    addColLHL (addColLHL A j₀ u) j₀ v = addColLHL A j₀ (u + v) := by
  ext i j
  by_cases hj : j = j₀ <;> simp [addColLHL, hj, add_assoc]

private lemma addColLHL_zero {n m : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2)) (j₀ : Fin n) :
    addColLHL A j₀ 0 = A := by
  ext i j
  by_cases hj : j = j₀ <;> simp [addColLHL, hj]

private lemma addColLHL_mulVec {n m : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2)) (j₀ : Fin n)
    (u : Fin m → ZMod 2) (z : Fin n → ZMod 2) :
    (addColLHL A j₀ u).mulVec z = A.mulVec z + fun i => u i * z j₀ := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Pi.add_apply, addColLHL]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
  simp only [↓reduceIte]
  have herase :
      ∑ j ∈ Finset.univ.erase j₀, (if j = j₀ then A i j + u i else A i j) * z j =
        ∑ j ∈ Finset.univ.erase j₀, A i j * z j := by
    refine Finset.sum_congr rfl fun j hj => ?_
    simp [Finset.ne_of_mem_erase hj]
  rw [herase]
  ring

private lemma zmod2_sub_eq_one_lhl {a b : ZMod 2} (hne : a ≠ b) : a - b = 1 := by
  revert a b hne
  decide

/-- **Exact Collision Count for `𝔽₂`-Linear Matrix Hashing:**
For distinct `x₁ ≠ x₂` in `𝔽₂ⁿ`, `2^m * #{A | A *ᵥ x₁ = A *ᵥ x₂} = |Matrix (Fin m) (Fin n) (ZMod 2)|`. -/
theorem linearHash_collision_count (n m : ℕ) {x₁ x₂ : Fin n → ZMod 2} (hne : x₁ ≠ x₂) :
    2 ^ m *
      (Finset.univ.filter fun A : Matrix (Fin m) (Fin n) (ZMod 2) =>
        A.mulVec x₁ = A.mulVec x₂).card =
      Fintype.card (Matrix (Fin m) (Fin n) (ZMod 2)) := by
  have ⟨j₀, hj₀⟩ : ∃ j₀ : Fin n, x₁ j₀ ≠ x₂ j₀ := Function.ne_iff.mp hne
  let d : Fin n → ZMod 2 := x₁ - x₂
  have hd : d j₀ = 1 := zmod2_sub_eq_one_lhl hj₀
  let Ker := {A : Matrix (Fin m) (Fin n) (ZMod 2) // A.mulVec d = 0}
  let Φ : (Fin m → ZMod 2) × Ker ≃ Matrix (Fin m) (Fin n) (ZMod 2) :=
    { toFun := fun ⟨u, ⟨A, _⟩⟩ => addColLHL A j₀ u
      invFun := fun A' =>
        (A'.mulVec d, ⟨addColLHL A' j₀ (-(A'.mulVec d)), by
          rw [addColLHL_mulVec]
          ext i
          simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply, hd, mul_one]
          ring⟩)
      left_inv := by
        rintro ⟨u, ⟨A, hA⟩⟩
        have hu : (addColLHL A j₀ u).mulVec d = u := by
          rw [addColLHL_mulVec, hA]
          ext i
          simp only [Pi.add_apply, Pi.zero_apply, hd, mul_one, zero_add]
        refine Prod.ext hu ?_
        apply Subtype.ext
        dsimp only
        rw [hu, addColLHL_addColLHL, add_neg_cancel, addColLHL_zero]
      right_inv := by
        intro A'
        simp only [addColLHL_addColLHL, neg_add_cancel, addColLHL_zero] }
  have hcard := Fintype.card_congr Φ
  have hker : Fintype.card Ker =
      (Finset.univ.filter fun A : Matrix (Fin m) (Fin n) (ZMod 2) =>
        A.mulVec x₁ = A.mulVec x₂).card := by
    rw [Fintype.card_subtype]
    congr 1
    ext A
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, d, Matrix.mulVec_sub, sub_eq_zero]
  simpa [Fintype.card_prod, Fintype.card_fun, ZMod.card, hker] using hcard

/-- **Concrete 2-Universal Hash Family (`𝔽₂`-Linear Matrix Hashing):**
`h(A, x) = A *ᵥ x` from `𝔽₂ⁿ` to `𝔽₂ᵐ` is `2^{-m}`-universal. -/
theorem linearHash_isUniversal (n m : ℕ) :
    IsAlmostUniversal
      (fun (A : Matrix (Fin m) (Fin n) (ZMod 2)) (x : Fin n → ZMod 2) => A.mulVec x)
      ((2 : ℝ) ^ m)⁻¹ := by
  intro x₁ x₂ hne
  have hcnt := linearHash_collision_count n m hne
  have hcntR :
      (2 : ℝ) ^ m *
        ((Finset.univ.filter fun A : Matrix (Fin m) (Fin n) (ZMod 2) =>
          A.mulVec x₁ = A.mulVec x₂).card : ℝ) =
        (Fintype.card (Matrix (Fin m) (Fin n) (ZMod 2)) : ℝ) := by
    exact_mod_cast hcnt
  have hM_pos : (0 : ℝ) < (Fintype.card (Matrix (Fin m) (Fin n) (ZMod 2)) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have h2m_ne : (2 : ℝ) ^ m ≠ 0 := by positivity
  rw [div_le_iff₀ hM_pos]
  rw [← hcntR]
  have heq : ((2 : ℝ) ^ m)⁻¹ *
      ((2 : ℝ) ^ m *
        ((Finset.univ.filter fun A : Matrix (Fin m) (Fin n) (ZMod 2) =>
          A.mulVec x₁ = A.mulVec x₂).card : ℝ)) =
      ((Finset.univ.filter fun A : Matrix (Fin m) (Fin n) (ZMod 2) =>
        A.mulVec x₁ = A.mulVec x₂).card : ℝ) := by
    field_simp [h2m_ne]
  linarith

end LeftoverHash

end ComplexityTheory
