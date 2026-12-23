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
# The Fourier min-entropy–influence conjecture

O'Donnell, Wright, and Zhou asked whether the Fourier min-entropy of every Boolean function is
bounded by a constant multiple of its total influence. This is the min-entropy weakening of the
Fourier entropy–influence conjecture. It is known for several restricted classes, including
monotone functions and read-once formulas, and remains open in general.

*References:*
* R. O'Donnell, J. Wright, and Y. Zhou, *The Fourier entropy-influence conjecture for certain
  classes of Boolean functions*, ICALP 2011.
* S. Arunachalam, S. Chakraborty, M. Koucký, N. Saurabh, and R. de Wolf, *Improved bounds on
  Fourier entropy and min-entropy*, ACM Trans. Comput. Theory 2021.
* A. Biswas and P. Sarkar, *A lower bound on the constant in the Fourier min-entropy/influence
  conjecture*, Discrete Appl. Math. **364** (2025), 23–32.
-/

@[expose] public section

open scoped BigOperators

namespace FourierMinEntropyInfluenceConjecture

variable {n : ℕ}

/-- A Boolean function takes only the values `-1` and `1`. -/
def IsBooleanFunc (f : (Fin n → Bool) → ℝ) : Prop :=
  ∀ x, f x = 1 ∨ f x = -1

/-- The sign bit: `true` contributes `-1` and `false` contributes `+1`. -/
def bitSign (b : Bool) : ℝ :=
  if b then -1 else 1

/-- The Walsh character $\chi_S(x) = \prod_{i \in S} (-1)^{x_i}$. -/
def walshChar (S : Finset (Fin n)) (x : Fin n → Bool) : ℝ :=
  ∏ i ∈ S, bitSign (x i)

/-- The Fourier coefficient $\hat f(S) = 2^{-n} \sum_x f(x) \chi_S(x)$. -/
noncomputable def fourierCoeff (f : (Fin n → Bool) → ℝ) (S : Finset (Fin n)) : ℝ :=
  (∑ x : Fin n → Bool, f x * walshChar S x) / (2 : ℝ) ^ n

/-- Total influence, written as the Fourier formula $\sum_S |S| \hat f(S)^2$. -/
noncomputable def totalInfluence (f : (Fin n → Bool) → ℝ) : ℝ :=
  ∑ S : Finset (Fin n), (S.card : ℝ) * fourierCoeff f S ^ 2

/-- Flip coordinate `i`. -/
def flipCoord (x : Fin n → Bool) (i : Fin n) : Fin n → Bool :=
  Function.update x i (!(x i))

/-- Combinatorial total influence: the average number of sensitive coordinates. -/
noncomputable def combinatorialInfluence (f : (Fin n → Bool) → ℝ) : ℝ :=
  (∑ x : Fin n → Bool, ∑ i : Fin n, if f x ≠ f (flipCoord x i) then (1 : ℝ) else 0) /
    (2 : ℝ) ^ n

/--
**The Fourier min-entropy–influence conjecture.**

There is a constant $C > 0$ such that every Boolean function has a Fourier coefficient satisfying
$\hat f(S)^2 \ge 2^{-C \mathbf{I}[f]}$.
-/
@[category research open, AMS 5 68]
theorem fourier_min_entropy_influence_conjecture :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ) (f : (Fin n → Bool) → ℝ), IsBooleanFunc f →
        ∃ S : Finset (Fin n),
          Real.rpow 2 (-C * totalInfluence f) ≤ fourierCoeff f S ^ 2 := by
  sorry

/-- Every Walsh character squares to $1$. -/
@[category test, AMS 5]
theorem walshChar_sq (S : Finset (Fin n)) (x : Fin n → Bool) : walshChar S x ^ 2 = 1 := by
  induction S using Finset.induction_on with
  | empty => simp [walshChar]
  | insert i S hi ih =>
    rw [walshChar, Finset.prod_insert hi, mul_pow]
    have hbit : bitSign (x i) ^ 2 = 1 := by cases x i <;> simp [bitSign]
    rw [hbit, one_mul]
    exact ih

@[category test, AMS 5]
lemma flipCoord_involutive (i : Fin n) :
    Function.Involutive (fun x : Fin n → Bool => flipCoord x i) := by
  intro x
  ext j
  by_cases h : j = i
  · subst h
    simp [flipCoord]
  · simp [flipCoord, Function.update_of_ne h]

@[category test, AMS 5]
lemma walshChar_flip_of_mem {S : Finset (Fin n)} {i : Fin n} (hi : i ∈ S) (x : Fin n → Bool) :
    walshChar S (flipCoord x i) = -walshChar S x := by
  have hrest : ∏ j ∈ S.erase i, bitSign (flipCoord x i j) = ∏ j ∈ S.erase i, bitSign (x j) :=
    Finset.prod_congr rfl fun j hj => by
      simp [flipCoord, Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [walshChar, walshChar, ← Finset.mul_prod_erase S _ hi, ← Finset.mul_prod_erase S _ hi, hrest]
  cases hx : x i <;> simp [flipCoord, bitSign, hx]

/-- The Walsh characters are orthogonal. -/
@[category test, AMS 5]
theorem sum_walshChar_eq_zero (S : Finset (Fin n)) :
    ∑ x : Fin n → Bool, walshChar S x = if S = ∅ then (2 : ℝ) ^ n else 0 := by
  split_ifs with hS
  · subst hS
    simp [walshChar, Fintype.card_bool]
  · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.2 hS
    let e : (Fin n → Bool) ≃ (Fin n → Bool) :=
      (flipCoord_involutive i).toPerm _
    have hsum : ∑ x : Fin n → Bool, walshChar S (e x) = ∑ x : Fin n → Bool, walshChar S x :=
      Fintype.sum_equiv e _ _ fun _ => rfl
    have hflip : ∑ x : Fin n → Bool, walshChar S (e x) = -∑ x : Fin n → Bool, walshChar S x := by
      simp [e, walshChar_flip_of_mem hi, Finset.sum_neg_distrib]
    linarith

@[category test, AMS 5]
lemma bitSign_mul_self (b : Bool) : bitSign b * bitSign b = 1 := by
  cases b <;> simp [bitSign]

/-- The product of two Walsh characters is the character of the symmetric difference. -/
@[category test, AMS 5]
lemma walshChar_mul (S T : Finset (Fin n)) (x : Fin n → Bool) :
    walshChar S x * walshChar T x = walshChar (symmDiff S T) x := by
  have hS : walshChar S x =
      (∏ i ∈ S ∩ T, bitSign (x i)) * ∏ i ∈ S \ T, bitSign (x i) := by
    rw [walshChar, ← Finset.prod_union]
    · congr 1
      ext i
      simp
    · exact Finset.disjoint_left.2 fun i hiS hiD => (Finset.mem_sdiff.1 hiD).2 (Finset.mem_inter.1 hiS).2
  have hT : walshChar T x =
      (∏ i ∈ S ∩ T, bitSign (x i)) * ∏ i ∈ T \ S, bitSign (x i) := by
    rw [walshChar, ← Finset.prod_union]
    · congr 1
      ext i
      simp
      tauto
    · exact Finset.disjoint_left.2 fun i hiT hiD => (Finset.mem_sdiff.1 hiD).2 (Finset.mem_inter.1 hiT).1
  have hΔ : walshChar (symmDiff S T) x =
      (∏ i ∈ S \ T, bitSign (x i)) * ∏ i ∈ T \ S, bitSign (x i) := by
    rw [walshChar, symmDiff_def, ← Finset.prod_union]
    exact Finset.disjoint_left.2 fun i hiS hiT =>
      (Finset.mem_sdiff.1 hiS).2 (Finset.mem_sdiff.1 hiT).1
  rw [hS, hT, hΔ]
  have hsq : (∏ i ∈ S ∩ T, bitSign (x i)) * ∏ i ∈ S ∩ T, bitSign (x i) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => bitSign_mul_self (x i)
  calc
    ((∏ i ∈ S ∩ T, bitSign (x i)) * ∏ i ∈ S \ T, bitSign (x i)) *
        ((∏ i ∈ S ∩ T, bitSign (x i)) * ∏ i ∈ T \ S, bitSign (x i))
        = ((∏ i ∈ S ∩ T, bitSign (x i)) * ∏ i ∈ S ∩ T, bitSign (x i)) *
            ((∏ i ∈ S \ T, bitSign (x i)) * ∏ i ∈ T \ S, bitSign (x i)) := by ring
    _ = (∏ i ∈ S \ T, bitSign (x i)) * ∏ i ∈ T \ S, bitSign (x i) := by rw [hsq, one_mul]

/-- The sum of $\chi_S(x)\chi_S(y)$ over all characters is $2^n$ if $x = y$ and $0$ otherwise. -/
@[category test, AMS 5]
lemma sum_walshChar_mul (x y : Fin n → Bool) :
    ∑ S : Finset (Fin n), walshChar S x * walshChar S y =
      if x = y then (2 : ℝ) ^ n else 0 := by
  have hprod : ∑ S : Finset (Fin n), walshChar S x * walshChar S y =
      ∏ i : Fin n, (1 + bitSign (x i) * bitSign (y i)) := by
    simp only [walshChar, ← Finset.prod_mul_distrib]
    have huniv : (Finset.univ : Finset (Finset (Fin n))) =
        (Finset.univ : Finset (Fin n)).powerset := by
      ext S
      simp
    rw [huniv, ← Finset.prod_one_add]
  rw [hprod]
  split_ifs with hxy
  · subst hxy
    simp [bitSign_mul_self]
    norm_num
  · have hne : ¬ ∀ i, x i = y i := fun h => hxy (funext h)
    obtain ⟨i, hi⟩ := not_forall.mp hne
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    have hsign : bitSign (x i) * bitSign (y i) = -1 := by
      cases hx : x i <;> cases hy : y i <;> simp_all [bitSign]
    simp [hsign]

/-- Total influence is nonnegative. -/
@[category test, AMS 5]
theorem totalInfluence_nonneg (f : (Fin n → Bool) → ℝ) : 0 ≤ totalInfluence f := by
  refine Finset.sum_nonneg fun S _ => ?_
  exact mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)

/-- Parseval's identity: a Boolean function has squared Fourier coefficients summing to $1$. -/
@[category test, AMS 5]
theorem parseval_boolean {f : (Fin n → Bool) → ℝ} (hf : IsBooleanFunc f) :
    ∑ S : Finset (Fin n), fourierCoeff f S ^ 2 = 1 := by
  have hsq : ∀ x, f x ^ 2 = 1 := by
    intro x
    rcases hf x with h | h <;> simp [h]
  have hexpand :
      ∑ S : Finset (Fin n), fourierCoeff f S ^ 2 =
        (∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
          f x * f y * ∑ S : Finset (Fin n), walshChar S x * walshChar S y) /
          ((2 : ℝ) ^ n) ^ 2 := by
    simp only [fourierCoeff, div_pow, ← Finset.sum_div]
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
      ∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
          f x * f y * (if x = y then (2 : ℝ) ^ n else 0) =
        ∑ x : Fin n → Bool, f x * f x * (2 : ℝ) ^ n := by
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [Finset.sum_ite_eq]
  rw [hdiag]
  simp_rw [← pow_two, hsq]
  have hcard : (Fintype.card (Fin n → Bool) : ℝ) = (2 : ℝ) ^ n := by
    simp [Fintype.card_bool]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
  field_simp

/-- Fourier coefficients of a constant function. -/
@[category test, AMS 5]
lemma fourierCoeff_const_one (S : Finset (Fin n)) :
    fourierCoeff (fun _ : Fin n → Bool => (1 : ℝ)) S = if S = ∅ then 1 else 0 := by
  simp only [fourierCoeff, one_mul, sum_walshChar_eq_zero]
  split_ifs <;> simp

/-- A constant Boolean function has total influence $0$ and a Fourier coefficient of absolute value $1$. -/
@[category test, AMS 5]
theorem fmei_const :
    totalInfluence (fun _ : Fin n → Bool => (1 : ℝ)) = 0 ∧
      ∃ S : Finset (Fin n),
        fourierCoeff (fun _ : Fin n → Bool => (1 : ℝ)) S ^ 2 = 1 ∧
          (1 : ℝ) ≥ (2 : ℝ) ^ (0 : ℝ) := by
  refine ⟨?_, ∅, ?_, ?_⟩
  · simp [totalInfluence, fourierCoeff_const_one]
  · simp [fourierCoeff_const_one]
  · norm_num

/-- A parity function is its own unique nonzero Fourier coefficient. -/
@[category test, AMS 5]
lemma fourierCoeff_walshChar (T S : Finset (Fin n)) :
    fourierCoeff (walshChar T) S = if S = T then 1 else 0 := by
  have hmul : ∀ x, walshChar T x * walshChar S x = walshChar (symmDiff T S) x :=
    fun x => walshChar_mul T S x
  simp only [fourierCoeff, hmul, sum_walshChar_eq_zero]
  by_cases h : S = T
  · subst h
    simp [symmDiff_self]
  · have hne : symmDiff T S ≠ ∅ := by
      intro hempty
      exact h (symmDiff_eq_bot.1 hempty).symm
    simp [h, hne]

/-- A parity function of weight $k$ has total influence $k$, and its Fourier mass is concentrated on one character. -/
@[category test, AMS 5]
theorem fmei_parity (T : Finset (Fin n)) (C : ℝ) (hC : 0 ≤ C) :
    totalInfluence (walshChar T) = T.card ∧
      fourierCoeff (walshChar T) T ^ 2 = 1 ∧
        Real.rpow 2 (-C * totalInfluence (walshChar T)) ≤
          fourierCoeff (walshChar T) T ^ 2 := by
  have hinf : totalInfluence (walshChar T) = T.card := by
    simp [totalInfluence, fourierCoeff_walshChar]
  have hcoeff : fourierCoeff (walshChar T) T ^ 2 = 1 := by
    simp [fourierCoeff_walshChar]
  refine ⟨hinf, hcoeff, ?_⟩
  rw [hcoeff, hinf]
  have hexp : -C * (T.card : ℝ) ≤ 0 := by
    have : 0 ≤ C * (T.card : ℝ) := mul_nonneg hC (Nat.cast_nonneg _)
    linarith
  have hpow : Real.rpow 2 (-C * (T.card : ℝ)) ≤ Real.rpow 2 0 :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
  simpa using hpow

/-- The dictator on the first coordinate of a nonempty cube has total influence $1$. -/
@[category test, AMS 5]
theorem fmei_dictator :
    totalInfluence (walshChar ({0} : Finset (Fin (n + 1)))) = 1 := by
  simpa using (fmei_parity ({0} : Finset (Fin (n + 1))) 0 (by norm_num)).1

end FourierMinEntropyInfluenceConjecture
