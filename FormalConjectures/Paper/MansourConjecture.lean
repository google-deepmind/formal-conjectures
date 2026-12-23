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
# Mansour's conjecture on Fourier concentration of DNF formulas

Mansour conjectured that the Fourier spectrum of a size-$t$ DNF is $\varepsilon$-concentrated on
$t^{O(\log(1/\varepsilon))}$ characters. The best general bound remains Mansour's
$t^{O(\log\log t)}$ dependence, and the polynomial form of the conjecture is open.

*References:*
* Y. Mansour, *Learning Boolean functions via the Fourier transform*, in
  *Theoretical Advances in Neural Computation and Learning*, Kluwer (1994), 391–424.
* R. O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press (2014).
* V. Lecomte and L.-Y. Tan, *Sharper bounds on the Fourier concentration of DNFs*, 2021.
-/

@[expose] public section

open scoped BigOperators

namespace MansourConjecture

variable {n : ℕ}

/-- The sign bit: `true` contributes `-1` and `false` contributes `+1`. -/
def bitSign (b : Bool) : ℝ :=
  if b then -1 else 1

/-- The Walsh character $\chi_S(x) = \prod_{i \in S} (-1)^{x_i}$. -/
def walshChar (S : Finset (Fin n)) (x : Fin n → Bool) : ℝ :=
  ∏ i ∈ S, bitSign (x i)

/-- The Fourier coefficient $\hat f(S) = 2^{-n} \sum_x f(x) \chi_S(x)$. -/
noncomputable def fourierCoeff (f : (Fin n → Bool) → ℝ) (S : Finset (Fin n)) : ℝ :=
  (∑ x : Fin n → Bool, f x * walshChar S x) / (2 : ℝ) ^ n

/-- A term is a conjunction of literals. It is satisfied when every literal matches. -/
def termSat (T : Finset (Fin n × Bool)) (x : Fin n → Bool) : Prop :=
  ∀ lit ∈ T, x lit.1 = lit.2

/-- A DNF is a disjunction of terms. -/
def dnfSat (D : Finset (Finset (Fin n × Bool))) (x : Fin n → Bool) : Prop :=
  ∃ T ∈ D, termSat T x

instance (T : Finset (Fin n × Bool)) (x : Fin n → Bool) : Decidable (termSat T x) :=
  inferInstanceAs (Decidable (∀ lit ∈ T, x lit.1 = lit.2))

instance (D : Finset (Finset (Fin n × Bool))) (x : Fin n → Bool) : Decidable (dnfSat D x) :=
  inferInstanceAs (Decidable (∃ T ∈ D, termSat T x))

/-- The $\{-1, 1\}$-valued evaluation of a DNF: `-1` when the formula is true. -/
def dnfEval (D : Finset (Finset (Fin n × Bool))) (x : Fin n → Bool) : ℝ :=
  if dnfSat D x then -1 else 1

/-- The spectrum of `f` is $\varepsilon$-concentrated on the family `F`. -/
noncomputable def IsFourierConcentrated (f : (Fin n → Bool) → ℝ)
    (F : Finset (Finset (Fin n))) (ε : ℝ) : Prop :=
  ∑ S ∈ Finset.univ.filter (fun S => S ∉ F), fourierCoeff f S ^ 2 ≤ ε

/--
**Mansour's conjecture.**

There is a constant $C > 0$ such that every DNF of size $t \ge 2$ is $\varepsilon$-concentrated on
at most $t^{C \log(1/\varepsilon)}$ Fourier characters, for every $\varepsilon \in (0, 1/2]$.
-/
@[category research open, AMS 5 68]
theorem mansour_conjecture :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ) (D : Finset (Finset (Fin n × Bool))),
        2 ≤ D.card →
          ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
            ∃ F : Finset (Finset (Fin n)),
              (F.card : ℝ) ≤ Real.rpow (D.card : ℝ) (C * Real.log (1 / ε)) ∧
                IsFourierConcentrated (dnfEval D) F ε := by
  sorry

/-- Every Walsh character squares to $1$. -/
@[category test, AMS 68]
theorem walshChar_sq (S : Finset (Fin n)) (x : Fin n → Bool) : walshChar S x ^ 2 = 1 := by
  induction S using Finset.induction_on with
  | empty => simp [walshChar]
  | insert i S hi ih =>
    rw [walshChar, Finset.prod_insert hi, mul_pow]
    have hbit : bitSign (x i) ^ 2 = 1 := by cases x i <;> simp [bitSign]
    rw [hbit, one_mul]
    exact ih

/-- Every DNF evaluation squares to $1$. -/
@[category test, AMS 68]
theorem dnfEval_sq (D : Finset (Finset (Fin n × Bool))) (x : Fin n → Bool) :
    dnfEval D x ^ 2 = 1 := by
  unfold dnfEval
  split_ifs <;> norm_num

/-- Flip coordinate `i` of a Boolean point. -/
def flipCoord (x : Fin n → Bool) (i : Fin n) : Fin n → Bool :=
  Function.update x i (!(x i))

@[category test, AMS 68]
lemma flipCoord_involutive (i : Fin n) :
    Function.Involutive (fun x : Fin n → Bool => flipCoord x i) := by
  intro x
  ext j
  by_cases h : j = i
  · subst h
    simp [flipCoord]
  · simp [flipCoord, Function.update_of_ne h]

@[category test, AMS 68]
lemma walshChar_flip_of_mem {S : Finset (Fin n)} {i : Fin n} (hi : i ∈ S) (x : Fin n → Bool) :
    walshChar S (flipCoord x i) = -walshChar S x := by
  have hrest : ∏ j ∈ S.erase i, bitSign (flipCoord x i j) = ∏ j ∈ S.erase i, bitSign (x j) :=
    Finset.prod_congr rfl fun j hj => by
      simp [flipCoord, Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [walshChar, walshChar, ← Finset.mul_prod_erase S _ hi, ← Finset.mul_prod_erase S _ hi, hrest]
  cases hx : x i <;> simp [flipCoord, bitSign, hx]

/-- The Walsh characters are orthogonal: the sum of $\chi_S$ is $2^n$ on the empty set and $0$ otherwise. -/
@[category test, AMS 68]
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

/-- The empty DNF is the constant function $1$. -/
@[category test, AMS 68]
lemma dnfEval_empty (x : Fin n → Bool) : dnfEval (∅ : Finset (Finset (Fin n × Bool))) x = 1 := by
  simp [dnfEval, dnfSat]

/-- The constant DNF has Fourier coefficient $1$ at the empty character and $0$ elsewhere. -/
@[category test, AMS 68]
theorem fourierCoeff_empty_dnf (S : Finset (Fin n)) :
    fourierCoeff (dnfEval (∅ : Finset (Finset (Fin n × Bool)))) S =
      if S = ∅ then 1 else 0 := by
  simp only [fourierCoeff, dnfEval_empty, one_mul, sum_walshChar_eq_zero]
  split_ifs <;> simp

@[category test, AMS 68]
lemma bitSign_mul_self (b : Bool) : bitSign b * bitSign b = 1 := by
  cases b <;> simp [bitSign]

@[category test, AMS 68]
lemma bitSign_mul_eq_one_iff (a b : Bool) : bitSign a * bitSign b = 1 ↔ a = b := by
  cases a <;> cases b <;> simp [bitSign] <;> norm_num

/-- The sum of $\chi_S(x)\chi_S(y)$ over all characters is $2^n$ if $x = y$ and $0$ otherwise. -/
@[category test, AMS 68]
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

/-- Parseval's identity for a DNF: the squared Fourier coefficients sum to $1$. -/
@[category test, AMS 68]
theorem parseval_boolean (D : Finset (Finset (Fin n × Bool))) :
    ∑ S : Finset (Fin n), fourierCoeff (dnfEval D) S ^ 2 = 1 := by
  have hsq : ∀ x, dnfEval D x ^ 2 = 1 := dnfEval_sq D
  have hexpand :
      ∑ S : Finset (Fin n), fourierCoeff (dnfEval D) S ^ 2 =
        (∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
          dnfEval D x * dnfEval D y *
            ∑ S : Finset (Fin n), walshChar S x * walshChar S y) /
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
          dnfEval D x * dnfEval D y * (if x = y then (2 : ℝ) ^ n else 0) =
        ∑ x : Fin n → Bool, dnfEval D x * dnfEval D x * (2 : ℝ) ^ n := by
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [Finset.sum_ite_eq]
  rw [hdiag]
  simp_rw [← pow_two, hsq]
  have hcard : (Fintype.card (Fin n → Bool) : ℝ) = (2 : ℝ) ^ n := by
    simp [Fintype.card_bool]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
  field_simp

end MansourConjecture
