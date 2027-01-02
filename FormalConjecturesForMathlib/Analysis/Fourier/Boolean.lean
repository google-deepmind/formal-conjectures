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

public import FormalConjecturesForMathlib.Data.ZMod.Fp
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Fourier analysis on the Boolean cube

Shared Walsh–Fourier definitions and basic character lemmas for functions on $\mathbb{F}_2^n$,
identifying each bit $b \in \mathbb{F}_2$ with $(-1)^b \in \{-1, 1\}$.
-/

@[expose] public section

open scoped BigOperators

namespace BooleanFourier

variable {n : ℕ}

/-- A Boolean function on $\mathbb{F}_2^n$ takes only the values $-1$ and $1$. -/
def IsBooleanFunc (f : 𝔽₂ n → ℝ) : Prop :=
  ∀ x, f x = 1 ∨ f x = -1

/-- The Walsh character $\chi_S(x) = \prod_{i \in S} (-1)^{x_i}$ on $\mathbb{F}_2^n$. -/
def walshChar (S : Finset (Fin n)) (x : 𝔽₂ n) : ℝ :=
  ∏ i ∈ S, (-1 : ℝ) ^ (x i).val

/-- The Fourier coefficient of $f : \mathbb{F}_2^n \to \mathbb{R}$ on $S \subseteq [n]$,
$$\hat{f}(S) = \mathbb{E}_x\Big[f(x) \chi_S(x)\Big],$$
for $x$ uniform on $\mathbb{F}_2^n$. -/
noncomputable def fourierCoeff (f : 𝔽₂ n → ℝ) (S : Finset (Fin n)) : ℝ :=
  𝔼 x, f x * walshChar S x

/-- Total influence of $f : \mathbb{F}_2^n \to \mathbb{R}$, written via the Fourier formula
$\mathbf{I}[f] = \sum_S |S| \hat{f}(S)^2$. -/
noncomputable def totalInfluence (f : 𝔽₂ n → ℝ) : ℝ :=
  ∑ S : Finset (Fin n), (S.card : ℝ) * fourierCoeff f S ^ 2

lemma neg_one_pow_zmod2_sq (b : ZMod 2) : ((-1 : ℝ) ^ b.val) ^ 2 = 1 := by
  rcases (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) b with rfl | rfl <;>
    simp [show (1 : ZMod 2).val = 1 from rfl]

lemma neg_one_pow_zmod2_mul_self (b : ZMod 2) : (-1 : ℝ) ^ b.val * (-1 : ℝ) ^ b.val = 1 := by
  simpa [sq] using neg_one_pow_zmod2_sq b

/-- Every Walsh character squares to $1$. -/
lemma walshChar_sq (S : Finset (Fin n)) (x : 𝔽₂ n) : walshChar S x ^ 2 = 1 := by
  unfold walshChar
  rw [← Finset.prod_pow]
  exact Finset.prod_eq_one fun i _ => neg_one_pow_zmod2_sq (x i)

/-- Flipping a coordinate in $S$ negates $\chi_S$. -/
lemma walshChar_flip_of_mem {S : Finset (Fin n)} {i : Fin n} (hi : i ∈ S) (x : 𝔽₂ n) :
    walshChar S (x + Pi.single i 1) = -walshChar S x := by
  unfold walshChar
  have hrest : ∏ j ∈ S.erase i, (-1 : ℝ) ^ ((x + Pi.single i 1 : 𝔽₂ n) j).val =
      ∏ j ∈ S.erase i, (-1 : ℝ) ^ (x j).val :=
    Finset.prod_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]
  rw [← Finset.mul_prod_erase S _ hi, ← Finset.mul_prod_erase S _ hi, hrest, Pi.add_apply,
    Pi.single_eq_same]
  rcases (by decide : ∀ b : ZMod 2, b = 0 ∨ b = 1) (x i) with h | h <;>
    simp [h, show (1 : ZMod 2).val = 1 from rfl, show ((1 : ZMod 2) + 1).val = 0 from rfl]

/-- The product of two Walsh characters is the character of the symmetric difference. -/
lemma walshChar_mul (T S : Finset (Fin n)) (x : 𝔽₂ n) :
    walshChar T x * walshChar S x = walshChar (symmDiff T S) x := by
  unfold walshChar
  rw [← Finset.prod_sdiff (Finset.inter_subset_left (s₁ := T) (s₂ := S)),
    ← Finset.prod_sdiff (Finset.inter_subset_right (s₁ := T) (s₂ := S))]
  have hsq : (∏ i ∈ T ∩ S, (-1 : ℝ) ^ (x i).val) * (∏ i ∈ T ∩ S, (-1 : ℝ) ^ (x i).val) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => neg_one_pow_zmod2_mul_self (x i)
  have hdisj : Disjoint (T \ (T ∩ S)) (S \ (T ∩ S)) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    simp only [Finset.mem_sdiff, Finset.mem_inter] at ha hb
    exact ha.2 ⟨ha.1, hb.1⟩
  have hunion : (T \ (T ∩ S)) ∪ (S \ (T ∩ S)) = symmDiff T S := by
    ext a
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter, Finset.mem_symmDiff]
    tauto
  calc
    (∏ i ∈ T \ (T ∩ S), (-1 : ℝ) ^ (x i).val) * (∏ i ∈ T ∩ S, (-1 : ℝ) ^ (x i).val) *
        ((∏ i ∈ S \ (T ∩ S), (-1 : ℝ) ^ (x i).val) * (∏ i ∈ T ∩ S, (-1 : ℝ) ^ (x i).val))
      = (∏ i ∈ T \ (T ∩ S), (-1 : ℝ) ^ (x i).val) * (∏ i ∈ S \ (T ∩ S), (-1 : ℝ) ^ (x i).val) *
          ((∏ i ∈ T ∩ S, (-1 : ℝ) ^ (x i).val) * (∏ i ∈ T ∩ S, (-1 : ℝ) ^ (x i).val)) := by ring
    _ = (∏ i ∈ T \ (T ∩ S), (-1 : ℝ) ^ (x i).val) * (∏ i ∈ S \ (T ∩ S), (-1 : ℝ) ^ (x i).val) := by
        rw [hsq, mul_one]
    _ = ∏ i ∈ symmDiff T S, (-1 : ℝ) ^ (x i).val := by
        rw [← Finset.prod_union hdisj, hunion]

/-- The uniform expectation of $\chi_S$ is $1$ if $S = \emptyset$ and $0$ otherwise. -/
lemma expect_walshChar (S : Finset (Fin n)) :
    𝔼 x : 𝔽₂ n, walshChar S x = if S = ∅ then 1 else 0 := by
  split_ifs with hS
  · simp [walshChar, hS]
  obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.2 hS
  have h := Fintype.expect_equiv (Equiv.addRight (Pi.single i 1))
    (fun x : 𝔽₂ n ↦ walshChar S (x + Pi.single i 1))
    (fun x ↦ walshChar S x) fun _ ↦ rfl
  simp only [walshChar_flip_of_mem hi, Finset.expect_neg_distrib] at h
  linarith

/-- The constant function $1$ has $\hat{1}(\emptyset) = 1$ and $\hat{1}(S) = 0$ for $S \ne \emptyset$. -/
lemma fourierCoeff_const_one (S : Finset (Fin n)) :
    fourierCoeff (fun _ : 𝔽₂ n ↦ (1 : ℝ)) S = if S = ∅ then 1 else 0 := by
  simpa [fourierCoeff] using expect_walshChar S

/-- A Walsh character is its own unique nonzero Fourier coefficient. -/
lemma fourierCoeff_walshChar (T S : Finset (Fin n)) :
    fourierCoeff (walshChar T) S = if S = T then 1 else 0 := by
  simp only [fourierCoeff, walshChar_mul, expect_walshChar]
  by_cases h : S = T
  · subst h
    simp [symmDiff_self]
  · have hne : symmDiff T S ≠ ∅ := fun hempty => h (symmDiff_eq_bot.1 hempty).symm
    simp [h, hne]

/-- The sum of $\chi_S(x) \chi_S(y)$ over all $S$ is $2^n$ if $x = y$ and $0$ otherwise. -/
lemma sum_walshChar_mul (x y : 𝔽₂ n) :
    ∑ S : Finset (Fin n), walshChar S x * walshChar S y =
      if x = y then (2 : ℝ) ^ n else 0 := by
  have hprod : ∑ S : Finset (Fin n), walshChar S x * walshChar S y =
      ∏ i : Fin n, (1 + (-1 : ℝ) ^ (x i).val * (-1 : ℝ) ^ (y i).val) := by
    simp only [walshChar, ← Finset.prod_mul_distrib]
    have huniv : (Finset.univ : Finset (Finset (Fin n))) =
        (Finset.univ : Finset (Fin n)).powerset := by
      ext S
      simp
    rw [huniv, ← Finset.prod_one_add]
  rw [hprod]
  split_ifs with hxy
  · subst hxy
    simp only [neg_one_pow_zmod2_mul_self, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    norm_num
  · have hne : ¬ ∀ i, x i = y i := fun h => hxy (funext h)
    obtain ⟨i, hi⟩ := not_forall.mp hne
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rcases (by decide : ∀ b : ZMod 2, b = 0 ∨ b = 1) (x i) with hx | hx <;>
      rcases (by decide : ∀ b : ZMod 2, b = 0 ∨ b = 1) (y i) with hy | hy
    · exact absurd (hx.trans hy.symm) hi
    · simp [hx, hy, show (1 : ZMod 2).val = 1 from rfl]
    · simp [hx, hy, show (1 : ZMod 2).val = 1 from rfl]
    · exact absurd (hx.trans hy.symm) hi

/-- Parseval's identity for $\{-1, 1\}$-valued functions on $\mathbb{F}_2^n$. -/
lemma parseval_of_sq_eq_one {f : 𝔽₂ n → ℝ} (hsq : ∀ x, f x ^ 2 = 1) :
    ∑ S : Finset (Fin n), fourierCoeff f S ^ 2 = 1 := by
  have hcard : (Fintype.card (𝔽₂ n) : ℝ) = (2 : ℝ) ^ n := by
    simp [𝔽₂, 𝔽, ZMod.card]
  have hexpand :
      ∑ S : Finset (Fin n), fourierCoeff f S ^ 2 =
        (∑ x : 𝔽₂ n, ∑ y : 𝔽₂ n,
          f x * f y * ∑ S : Finset (Fin n), walshChar S x * walshChar S y) /
          ((2 : ℝ) ^ n) ^ 2 := by
    simp only [fourierCoeff, Finset.expect_eq_sum_div_card, Finset.card_univ, hcard, div_pow,
      ← Finset.sum_div]
    congr 1
    simp_rw [pow_two, Finset.sum_mul_sum]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Finset (Fin n))))]
    refine Finset.sum_congr rfl fun x _ => ?_
    refine Finset.sum_congr rfl fun y _ => ?_
    simp_rw [mul_mul_mul_comm]
    rw [← Finset.mul_sum]
  rw [hexpand]
  simp_rw [sum_walshChar_mul]
  have hdiag :
      ∑ x : 𝔽₂ n, ∑ y : 𝔽₂ n, f x * f y * (if x = y then (2 : ℝ) ^ n else 0) =
        ∑ x : 𝔽₂ n, f x * f x * (2 : ℝ) ^ n := by
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [Finset.sum_ite_eq]
  rw [hdiag]
  simp_rw [← pow_two, hsq]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
  field_simp

end BooleanFourier
