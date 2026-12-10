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
# Erdős Problem 214

*References:*
- [erdosproblems.com/214](https://www.erdosproblems.com/214)
- [CsTo94] Csizmadia, György and Tóth, Géza, *Note on a Ramsey-type problem in geometry*.
  J. Combin. Theory Ser. A (1994), 302-306.
- [EGMRSS75] Erdős, P. and Graham, R. L. and Montgomery, P. and Rothschild, B. L. and Spencer, J.
  and Straus, E. G., *Euclidean Ramsey theorems. II*. (1975), 529-557.
- [Ju79] Juhász, Rozália, *Ramsey type theorems in the plane*. J. Combin. Theory Ser. A (1979),
  152-160.
-/

@[expose] public section

open scoped Congruent EuclideanGeometry

namespace Erdos214

/-- The four vertices of a unit square. -/
def unitSquare : Fin 4 → ℝ² := ![!₂[0, 0], !₂[1, 0], !₂[1, 1], !₂[0, 1]]

/-- Colouring the points of `S` blue and the points of `Sᶜ` red gives a red/blue colouring of
$\mathbb{R}^2$; it is unit-distance-avoiding if no two blue points are distance $1$ apart. -/
def UnitDistanceAvoiding (S : Set ℝ²) : Prop := ∀ x ∈ S, ∀ y ∈ S, dist x y ≠ 1

/-- Any unit-distance-avoiding colouring contains a congruent red copy of every set of `n`
points. -/
def HasRedCopies (n : ℕ) : Prop :=
  ∀ S : Set ℝ², UnitDistanceAvoiding S → ∀ K : Fin n → ℝ², Function.Injective K →
    ∃ p : Fin n → ℝ², (∀ i, p i ∈ Sᶜ) ∧ (p ≅ K)

/-- The largest integer `k` such that any unit-distance-avoiding colouring contains a congruent
red copy of every set of `k` points. -/
noncomputable def k : ℕ := sSup {n | HasRedCopies n}

set_option linter.style.formal_proof_palomar false in
/--
Let $S\subset \mathbb{R}^2$ be such that no two points in $S$ are distance $1$ apart. Must the
complement of $S$ contain four points which form a unit square?

The answer is yes, proved by Juhász [Ju79], who proved more generally that the complement of $S$
must contain a congruent copy of any set of four points.
-/
@[category research solved, question, AMS 5 52, formal_proof using lean4 at "https://github.com/plby/lean-proofs/blob/main/src/v4.29.1/ErdosProblems/Erdos214.lean"]
theorem erdos_214 :
    ∀ S : Set ℝ², UnitDistanceAvoiding S →
      ∃ p : Fin 4 → ℝ², (∀ i, p i ∈ Sᶜ) ∧ (p ≅ unitSquare) := by
  sorry

/--
The answer is yes, proved by Juhász [Ju79], who proved more generally that the complement of $S$
must contain a congruent copy of any set of four points.
-/
@[category research solved, AMS 5 52]
theorem erdos_214.variants.juhasz : HasRedCopies 4 := by
  sorry

/--
Erdős, Graham, Montgomery, Rothschild, Spencer, and Straus [EGMRSS75] had earlier showed that
$3\leq k\leq 10^{12}$.
-/
@[category research solved, AMS 5 52]
theorem erdos_214.variants.egmrss : 3 ≤ k ∧ k ≤ 10 ^ 12 := by
  sorry

@[category API, AMS 5 52]
private theorem orth_norm_sq {e₀ e₁ v : ℝ²} (he0 : e₀ 0 ^ 2 + e₀ 1 ^ 2 = 1)
    (he1 : e₁ 0 ^ 2 + e₁ 1 ^ 2 = 1) (he01 : e₀ 0 * e₁ 0 + e₀ 1 * e₁ 1 = 0) :
    (v 0 * e₀ 0 + v 1 * e₀ 1) ^ 2 + (v 0 * e₁ 0 + v 1 * e₁ 1) ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  have hdet : (e₀ 0 * e₁ 1 - e₀ 1 * e₁ 0) ^ 2 = 1 := by
    have hlag : (e₀ 0 * e₁ 1 - e₀ 1 * e₁ 0) ^ 2 + (e₀ 0 * e₁ 0 + e₀ 1 * e₁ 1) ^ 2 =
        (e₀ 0 ^ 2 + e₀ 1 ^ 2) * (e₁ 0 ^ 2 + e₁ 1 ^ 2) := by ring
    rw [he0, he1, he01] at hlag; linarith
  rcases sq_eq_one_iff.mp hdet with hd | hd
  · have hsq : (e₁ 0 + e₀ 1) ^ 2 + (e₁ 1 - e₀ 0) ^ 2 = 0 := by linarith [he0, he1, hd]
    have h1 : e₁ 0 = -e₀ 1 := by nlinarith
    have h2 : e₁ 1 = e₀ 0 := by nlinarith
    rw [h1, h2]; linear_combination (v 0 ^ 2 + v 1 ^ 2) * he0
  · have hsq : (e₁ 0 - e₀ 1) ^ 2 + (e₁ 1 + e₀ 0) ^ 2 = 0 := by linarith [he0, he1, hd]
    have h1 : e₁ 0 = e₀ 1 := by nlinarith
    have h2 : e₁ 1 = -e₀ 0 := by nlinarith
    rw [h1, h2]; linear_combination (v 0 ^ 2 + v 1 ^ 2) * he0

@[category API, AMS 5 52]
private theorem nine_point_cover_pos {u v : ℝ} (hv : 0 ≤ v) (hvu : v ≤ u)
    (hR : u ^ 2 + v ^ 2 ≤ 4 / 3) :
    u ^ 2 + v ^ 2 < 1 / 4 ∨ (u - 7 / 8) ^ 2 + v ^ 2 < 1 / 4 ∨
      (u - 5 / 8) ^ 2 + (v - 5 / 8) ^ 2 < 1 / 4 := by
  by_cases h0 : u ^ 2 + v ^ 2 < 1 / 4
  · exact Or.inl h0
  push Not at h0
  by_cases hslope : v ≤ 2 / 5 * u
  · refine Or.inr (Or.inl ?_)
    by_cases hu : u ≤ 53 / 50
    · nlinarith [sq_nonneg (u - 7 / 8), sq_nonneg (2 / 5 * u - v)]
    · nlinarith
  · refine Or.inr (Or.inr ?_)
    push Not at hslope
    have hsq : 49 * (u ^ 2 + v ^ 2) ≤ 29 * (u + v) ^ 2 := by
      have : 0 ≤ (5 * v - 2 * u) * (5 * u - 2 * v) := mul_nonneg (by linarith) (by linarith)
      linarith
    by_cases hs : u + v ≤ 3 / 2
    · nlinarith [sq_nonneg (u + v - 1)]
    · nlinarith

@[category API, AMS 5 52]
private theorem hex_lattice_cover (o : ℝ²) :
    ∃ a b : ℤ, (o 0 - (2 * (a : ℝ) + (b : ℝ))) ^ 2 +
      (o 1 - Real.sqrt 3 * (b : ℝ)) ^ 2 ≤ 4 / 3 := by
  let w : ℝ := Real.sqrt 3
  have hw2 : w ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hw_pos : 0 < w := Real.sqrt_pos.mpr (by norm_num)
  let b₀ : ℤ := ⌊o 1 / w + 1 / 2⌋
  let a₀ : ℤ := ⌊(o 0 - (b₀ : ℝ)) / 2 + 1 / 2⌋
  set x : ℝ := o 0 - (2 * (a₀ : ℝ) + (b₀ : ℝ))
  set y : ℝ := o 1 - w * (b₀ : ℝ)
  have hx : |x| ≤ 1 := by
    have h1 := Int.floor_le ((o 0 - (b₀ : ℝ)) / 2 + 1 / 2)
    have h2 := Int.lt_floor_add_one ((o 0 - (b₀ : ℝ)) / 2 + 1 / 2)
    rw [abs_le]; constructor <;> linarith
  have hy : |y| ≤ w / 2 := by
    have h1 := Int.floor_le (o 1 / w + 1 / 2)
    have h2 := Int.lt_floor_add_one (o 1 / w + 1 / 2)
    rw [abs_le]
    constructor
    · have := (le_div_iff₀ hw_pos).mp (by linarith : (b₀ : ℝ) - 1 / 2 ≤ o 1 / w)
      linarith
    · have := (div_le_iff₀ hw_pos).mp (by linarith : o 1 / w ≤ (b₀ : ℝ) + 1 / 2)
      linarith
  by_cases hxy : |x| + w * |y| ≤ 2
  · refine ⟨a₀, b₀, ?_⟩
    change x ^ 2 + y ^ 2 ≤ 4 / 3
    rw [← sq_abs x, ← sq_abs y]
    by_cases hwy : w * |y| ≤ 1
    · have hwy2 : 3 * |y| ^ 2 ≤ 1 := by
        have : (w * |y|) ^ 2 ≤ 1 := by
          nlinarith only [mul_nonneg hw_pos.le (abs_nonneg y), hwy]
        linear_combination this - |y| ^ 2 * hw2
      nlinarith only [hx, hwy2, abs_nonneg x]
    · push Not at hwy
      have h1 : |x| ≤ 2 - w * |y| := by linarith
      have h2 : |x| ^ 2 ≤ (2 - w * |y|) ^ 2 := by nlinarith only [abs_nonneg x, h1]
      have h3 : (2 - w * |y|) ^ 2 + |y| ^ 2 = 4 * (|y| - w / 2) ^ 2 + 1 := by
        linear_combination (|y| ^ 2 - 1) * hw2
      have h4 : w / 3 ≤ |y| := by nlinarith only [hw2, hw_pos, hwy]
      have h5 : (|y| - w / 2) ^ 2 ≤ 1 / 12 := by
        have : (|y| - w / 2) ^ 2 ≤ (w / 6) ^ 2 := by nlinarith only [hy, h4]
        linear_combination this + (1 / 36 : ℝ) * hw2
      linarith
  · push Not at hxy
    let sy : ℤ := if 0 ≤ y then 1 else -1
    let a₁ : ℤ := if 0 ≤ y then (if 0 ≤ x then a₀ else a₀ - 1)
      else (if 0 ≤ x then a₀ + 1 else a₀)
    refine ⟨a₁, b₀ + sy, ?_⟩
    have hx' : (o 0 - (2 * (a₁ : ℝ) + ((b₀ + sy : ℤ) : ℝ))) ^ 2 = (1 - |x|) ^ 2 := by
      dsimp only [a₁, sy]
      split_ifs with hy0 hx0 hx0
      · rw [abs_of_nonneg hx0]; push_cast; dsimp only [x]; ring
      · rw [abs_of_neg (not_le.mp hx0)]; push_cast; dsimp only [x]; ring
      · rw [abs_of_nonneg hx0]; push_cast; dsimp only [x]; ring
      · rw [abs_of_neg (not_le.mp hx0)]; push_cast; dsimp only [x]; ring
    have hy' : (o 1 - w * ((b₀ + sy : ℤ) : ℝ)) ^ 2 = (w - |y|) ^ 2 := by
      dsimp only [sy]
      split_ifs with hy0
      · rw [abs_of_nonneg hy0]; push_cast; dsimp only [y]; ring
      · rw [abs_of_neg (not_le.mp hy0)]; push_cast; dsimp only [y]; ring
    change (o 0 - (2 * (a₁ : ℝ) + ((b₀ + sy : ℤ) : ℝ))) ^ 2 +
      (o 1 - w * ((b₀ + sy : ℤ) : ℝ)) ^ 2 ≤ 4 / 3
    rw [hx', hy']
    have h1 : 1 - |x| ≤ w * |y| - 1 := by linarith
    have h2 : (1 - |x|) ^ 2 ≤ (w * |y| - 1) ^ 2 := by nlinarith only [hx, h1]
    have h3 : (w * |y| - 1) ^ 2 + (w - |y|) ^ 2 = 4 * (|y| - w / 2) ^ 2 + 1 := by
      linear_combination |y| ^ 2 * hw2
    have h4 : w / 3 ≤ |y| := by nlinarith only [hw2, hw_pos, hx, hxy]
    have h5 : (|y| - w / 2) ^ 2 ≤ 1 / 12 := by
      have : (|y| - w / 2) ^ 2 ≤ (w / 6) ^ 2 := by nlinarith only [hy, h4]
      linear_combination this + (1 / 36 : ℝ) * hw2
    linarith

/--
Juhász [Ju79] also improved the upper bound to $k\leq 11$.
-/
@[category research solved, AMS 5 52]
theorem erdos_214.variants.juhasz_twelve_points : ¬ HasRedCopies 12 := by
  have hdist2 : ∀ x y : ℝ², dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := fun x y => by
    rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
    simp [Real.dist_eq]
  intro hH
  let w : ℝ := Real.sqrt 3
  have hw2 : w ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hw_pos : 0 < w := Real.sqrt_pos.mpr (by norm_num)
  let L : ℤ → ℤ → ℝ² := fun a b => !₂[2 * (a : ℝ) + (b : ℝ), w * (b : ℝ)]
  let S : Set ℝ² := {x | ∃ a b : ℤ, dist x (L a b) < 1 / 2}
  have hS : UnitDistanceAvoiding S := by
    rintro x ⟨a, b, hx⟩ y ⟨a', b', hy⟩ hd
    by_cases h : a = a' ∧ b = b'
    · rcases h with ⟨rfl, rfl⟩
      have := dist_triangle_right x y (L a b)
      linarith
    · have hL : 2 ≤ dist (L a b) (L a' b') := by
        have hne : a - a' ≠ 0 ∨ b - b' ≠ 0 := by
          by_contra h0; push Not at h0; exact h ⟨sub_eq_zero.mp h0.1, sub_eq_zero.mp h0.2⟩
        have hint : (1 : ℤ) ≤ (a - a') ^ 2 + (a - a') * (b - b') + (b - b') ^ 2 := by
          rcases hne with ha | hb
          · by_cases hb0 : b - b' = 0
            · nlinarith [sq_pos_of_ne_zero ha, hb0]
            · nlinarith [sq_pos_of_ne_zero hb0, sq_nonneg (2 * (a - a') + (b - b'))]
          · nlinarith [sq_pos_of_ne_zero hb, sq_nonneg (2 * (a - a') + (b - b'))]
        have hreal : (1 : ℝ) ≤ ((a : ℝ) - a') ^ 2 + ((a : ℝ) - a') * ((b : ℝ) - b') +
            ((b : ℝ) - b') ^ 2 := by exact_mod_cast hint
        have hsq : 4 ≤ dist (L a b) (L a' b') ^ 2 := by
          rw [hdist2]; simp only [L, Matrix.cons_val_zero, Matrix.cons_val_one]
          have h_id : (2 * (a : ℝ) + b - (2 * a' + b')) ^ 2 + (w * b - w * b') ^ 2 =
              4 * (((a : ℝ) - a') ^ 2 + ((a : ℝ) - a') * ((b : ℝ) - b') +
                ((b : ℝ) - b') ^ 2) := by
            linear_combination ((b : ℝ) - b') ^ 2 * hw2
          linarith
        nlinarith [dist_nonneg (x := L a b) (y := L a' b')]
      linarith [dist_triangle (L a b) x (L a' b'), dist_triangle x y (L a' b'),
        dist_comm (L a b) x]
  let Kq : Fin 12 → ℤ × ℤ :=
    ![(0, 0), (7, 0), (-7, 0), (0, 7), (0, -7),
      (5, 5), (-5, 5), (5, -5), (-5, -5),
      (16, 0), (24, 0), (32, 0)]
  let K : Fin 12 → ℝ² := fun i => !₂[(Kq i).1 / 8, (Kq i).2 / 8]
  have hK_inj : Function.Injective K := by
    have hKq : Function.Injective Kq := by decide
    intro i j hij
    have h0 : ((Kq i).1 : ℝ) / 8 = (Kq j).1 / 8 := by
      simpa [K] using congrArg (fun v : ℝ² => v 0) hij
    have h1 : ((Kq i).2 : ℝ) / 8 = (Kq j).2 / 8 := by
      simpa [K] using congrArg (fun v : ℝ² => v 1) hij
    have h0' : ((Kq i).1 : ℝ) = (Kq j).1 := by linarith
    have h1' : ((Kq i).2 : ℝ) = (Kq j).2 := by linarith
    exact hKq (Prod.ext (Int.cast_injective h0') (Int.cast_injective h1'))
  obtain ⟨p, hp, hcong⟩ := hH S hS K hK_inj
  have hd_eq : ∀ i j : Fin 12, dist (p i) (p j) ^ 2 = dist (K i) (K j) ^ 2 := fun i j => by
    rw [congruent_iff_dist_eq.mp hcong i j]
  let o : ℝ² := p 0
  let e₀ : ℝ² := (8 / 7 : ℝ) • (p 1 - p 0)
  let e₁ : ℝ² := (8 / 7 : ℝ) • (p 3 - p 0)
  have hK0 : K 0 0 = 0 ∧ K 0 1 = 0 := by simp [K, Kq]
  have hK1 : K 1 0 = 7 / 8 ∧ K 1 1 = 0 := by simp [K, Kq]
  have hK3 : K 3 0 = 0 ∧ K 3 1 = 7 / 8 := by simp [K, Kq]
  have he0 : e₀ 0 ^ 2 + e₀ 1 ^ 2 = 1 := by
    have h1 := hd_eq 1 0; rw [hdist2, hdist2, hK1.1, hK1.2, hK0.1, hK0.2] at h1
    simp only [e₀, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    linear_combination (64 / 49 : ℝ) * h1
  have he1 : e₁ 0 ^ 2 + e₁ 1 ^ 2 = 1 := by
    have h1 := hd_eq 3 0; rw [hdist2, hdist2, hK3.1, hK3.2, hK0.1, hK0.2] at h1
    simp only [e₁, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    linear_combination (64 / 49 : ℝ) * h1
  have he01 : e₀ 0 * e₁ 0 + e₀ 1 * e₁ 1 = 0 := by
    have h1 := hd_eq 1 3; rw [hdist2, hdist2, hK1.1, hK1.2, hK3.1, hK3.2] at h1
    simp only [e₀, e₁, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at he0 he1 ⊢
    linear_combination (1 / 2 : ℝ) * he0 + (1 / 2 : ℝ) * he1 - (32 / 49 : ℝ) * h1
  have hdot0 : ∀ idx : Fin 12,
      (p idx 0 - o 0) * e₀ 0 + (p idx 1 - o 1) * e₀ 1 = K idx 0 := fun idx => by
    have h1 := hd_eq idx 0; have h2 := hd_eq idx 1
    rw [hdist2, hdist2] at h1 h2
    rw [hK0.1, hK0.2] at h1; rw [hK1.1, hK1.2] at h2
    simp only [o, e₀, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at he0 ⊢
    linear_combination (4 / 7 : ℝ) * (h1 - h2) + (7 / 16 : ℝ) * he0
  have hdot1 : ∀ idx : Fin 12,
      (p idx 0 - o 0) * e₁ 0 + (p idx 1 - o 1) * e₁ 1 = K idx 1 := fun idx => by
    have h1 := hd_eq idx 0; have h2 := hd_eq idx 3
    rw [hdist2, hdist2] at h1 h2
    rw [hK0.1, hK0.2] at h1; rw [hK3.1, hK3.2] at h2
    simp only [o, e₁, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at he1 ⊢
    linear_combination (4 / 7 : ℝ) * (h1 - h2) + (7 / 16 : ℝ) * he1
  have hlat : ∃ a b : ℤ, dist o (L a b) ^ 2 ≤ 4 / 3 := by
    obtain ⟨a, b, hab⟩ := hex_lattice_cover o
    refine ⟨a, b, ?_⟩
    rw [hdist2]; simpa only [L, w, Matrix.cons_val_zero, Matrix.cons_val_one] using hab
  obtain ⟨a, b, hab⟩ := hlat
  let q : ℝ² := L a b
  let u : ℝ := (q 0 - o 0) * e₀ 0 + (q 1 - o 1) * e₀ 1
  let v : ℝ := (q 0 - o 0) * e₁ 0 + (q 1 - o 1) * e₁ 1
  have huv : u ^ 2 + v ^ 2 ≤ 4 / 3 := by
    have h1 := orth_norm_sq (v := q - o) he0 he1 he01
    rw [hdist2] at hab
    simp only [u, v, q, PiLp.sub_apply] at h1 ⊢
    linarith
  have hcover : ∃ idx : Fin 12, (K idx 0 - u) ^ 2 + (K idx 1 - v) ^ 2 < 1 / 4 := by
    have hsym : ∀ {x y : ℝ}, 0 ≤ y → y ≤ x → x ^ 2 + y ^ 2 ≤ 4 / 3 →
        x ^ 2 + y ^ 2 < 1 / 4 ∨ (x - 7 / 8) ^ 2 + y ^ 2 < 1 / 4 ∨
          (x - 5 / 8) ^ 2 + (y - 5 / 8) ^ 2 < 1 / 4 :=
      fun hy hxy hR => nine_point_cover_pos hy hxy hR
    by_cases hswap : |v| ≤ |u|
    · rcases hsym (abs_nonneg v) hswap (by simpa [sq_abs] using huv) with h | h | h
      · exact ⟨0, by simp [K, Kq]; linarith [sq_abs u, sq_abs v]⟩
      · by_cases hu : 0 ≤ u
        · exact ⟨1, by simp [K, Kq]; rw [abs_of_nonneg hu] at h; linarith [sq_abs v]⟩
        · exact ⟨2, by simp [K, Kq]; rw [abs_of_neg (not_le.mp hu)] at h; linarith [sq_abs v]⟩
      · by_cases hu : 0 ≤ u <;> by_cases hv : 0 ≤ v
        · exact ⟨5, by simp [K, Kq]; rw [abs_of_nonneg hu, abs_of_nonneg hv] at h; linarith⟩
        · exact ⟨7, by
            simp [K, Kq]; rw [abs_of_nonneg hu, abs_of_neg (not_le.mp hv)] at h; linarith⟩
        · exact ⟨6, by
            simp [K, Kq]; rw [abs_of_neg (not_le.mp hu), abs_of_nonneg hv] at h; linarith⟩
        · exact ⟨8, by
            simp [K, Kq]
            rw [abs_of_neg (not_le.mp hu), abs_of_neg (not_le.mp hv)] at h; linarith⟩
    · push Not at hswap
      rcases hsym (abs_nonneg u) hswap.le (by simpa [sq_abs, add_comm] using huv) with h | h | h
      · exact ⟨0, by simp [K, Kq]; linarith [sq_abs u, sq_abs v]⟩
      · by_cases hv : 0 ≤ v
        · exact ⟨3, by simp [K, Kq]; rw [abs_of_nonneg hv] at h; linarith [sq_abs u]⟩
        · exact ⟨4, by simp [K, Kq]; rw [abs_of_neg (not_le.mp hv)] at h; linarith [sq_abs u]⟩
      · by_cases hu : 0 ≤ u <;> by_cases hv : 0 ≤ v
        · exact ⟨5, by simp [K, Kq]; rw [abs_of_nonneg hu, abs_of_nonneg hv] at h; linarith⟩
        · exact ⟨7, by
            simp [K, Kq]; rw [abs_of_nonneg hu, abs_of_neg (not_le.mp hv)] at h; linarith⟩
        · exact ⟨6, by
            simp [K, Kq]; rw [abs_of_neg (not_le.mp hu), abs_of_nonneg hv] at h; linarith⟩
        · exact ⟨8, by
            simp [K, Kq]
            rw [abs_of_neg (not_le.mp hu), abs_of_neg (not_le.mp hv)] at h; linarith⟩
  obtain ⟨idx, hidx⟩ := hcover
  have hpq : dist (p idx) q ^ 2 < 1 / 4 := by
    have h1 := orth_norm_sq (v := p idx - q) he0 he1 he01
    have h2 : (p idx - q) 0 * e₀ 0 + (p idx - q) 1 * e₀ 1 = K idx 0 - u := by
      have := hdot0 idx; simp only [u, PiLp.sub_apply]; linarith
    have h3 : (p idx - q) 0 * e₁ 0 + (p idx - q) 1 * e₁ 1 = K idx 1 - v := by
      have := hdot1 idx; simp only [v, PiLp.sub_apply]; linarith
    rw [h2, h3] at h1
    rw [hdist2]
    simp only [PiLp.sub_apply] at h1
    linarith
  have hmem : p idx ∈ S := ⟨a, b, by
    have : dist (p idx) q ^ 2 < (1 / 2 : ℝ) ^ 2 := by linarith
    nlinarith [dist_nonneg (x := p idx) (y := q)]⟩
  exact hp idx hmem

/--
The upper bound was improved further by Csizmadia and Tóth [CsTo94] to $k\leq 7$.
-/
@[category research solved, AMS 5 52]
theorem erdos_214.variants.csizmadia_toth : ¬ HasRedCopies 8 := by
  sorry

/--
The best known bounds currently are
$$4\leq k\leq 7.$$
-/
@[category research solved, AMS 5 52]
theorem erdos_214.variants.bounds : 4 ≤ k ∧ k ≤ 7 := by
  sorry

end Erdos214
