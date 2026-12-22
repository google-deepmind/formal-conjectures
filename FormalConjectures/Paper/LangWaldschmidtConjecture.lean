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
# The Lang–Waldschmidt Conjecture

The **Lang–Waldschmidt conjecture** (1978) predicts a sharp archimedean lower bound for
non-vanishing linear forms in logarithms of positive integers, strengthening Baker's theorem
to the threshold suggested by Dirichlet's pigeonhole principle.

In its multiplicative form, it asserts that for every $\varepsilon > 0$ there exists a constant
$C(\varepsilon) > 0$ such that for all positive integers $a_1, \dots, a_n$ and non-zero integers
$b_1, \dots, b_n$ with $a_1^{b_1} \cdots a_n^{b_n} \neq 1$,
$$
  \left|a_1^{b_1} \cdots a_n^{b_n} - 1\right|
  \ge \frac{C(\varepsilon)\, \max_j |b_j|}{\left|b_1 \cdots b_n\, a_1 \cdots a_n\right|^{1 + \varepsilon}}.
$$
This conjecture implies strong forms of the $abc$ conjecture as well as special cases of Vojta's
conjecture with truncated counting functions in arbitrary dimension.

*References:*
- [Lan78] S. Lang, *Elliptic Curves: Diophantine Analysis*, Grundlehren der Mathematischen
  Wissenschaften 231, Springer-Verlag, Berlin–New York, 1978, pp. 212–217.
- [Wal04] M. Waldschmidt, *Open Diophantine problems*, Mosc. Math. J. 4 (2004), no. 1,
  245–305, Conjecture 2.5.
- [Pas22] H. Pasten, *On the arithmetic case of Vojta's conjecture with truncated counting
  functions*, arXiv:2205.07841, Conjecture 5.1.
-/

@[expose] public section

namespace LangWaldschmidtConjecture

/--
**The Lang–Waldschmidt Conjecture** (multiplicative form; [Lan78], pp. 212–217; [Wal04],
Conjecture 2.5; [Pas22], Conjecture 5.1).

For every $\varepsilon > 0$, there exists a constant $C(\varepsilon) > 0$ depending only on
$\varepsilon$ such that for all $n \in \mathbb{N}$, all positive integers $a_1, \dots, a_n$, and
all non-zero integers $b_1, \dots, b_n$ with $a_1^{b_1} \cdots a_n^{b_n} \neq 1$,
$$
  \left|a_1^{b_1} \cdots a_n^{b_n} - 1\right|
  \ge \frac{C(\varepsilon)\, \max_j |b_j|}{\left|b_1 \cdots b_n\, a_1 \cdots a_n\right|^{1 + \varepsilon}}.
$$
-/
@[category research open, AMS 11]
theorem lang_waldschmidt_conjecture (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ) (a : Fin n → ℕ) (b : Fin n → ℤ),
        (∀ j, 0 < a j) → (∀ j, b j ≠ 0) →
        (∏ j : Fin n, (a j : ℝ) ^ (b j)) ≠ 1 →
        |∏ j : Fin n, (a j : ℝ) ^ (b j) - 1| ≥
          C * ((Finset.univ.sup fun j : Fin n => (b j).natAbs : ℕ) : ℝ) /
            ((∏ j : Fin n, (b j).natAbs * a j : ℕ) : ℝ) ^ (1 + ε) := by
  sorry

/--
**The Lang–Waldschmidt Conjecture** (logarithmic form; [Lan78], pp. 212–217; [Wal04],
Conjecture 2.5).

For every $\varepsilon > 0$, there exists a constant $C(\varepsilon) > 0$ such that for all
$n \in \mathbb{N}$, all positive integers $a_1, \dots, a_n$, and all non-zero integers
$b_1, \dots, b_n$ with $\sum_{j=1}^n b_j \log a_j \neq 0$,
$$
  \left|\sum_{j=1}^n b_j \log a_j\right|
  \ge \frac{C(\varepsilon)\, \max_j |b_j|}{\left|b_1 \cdots b_n\, a_1 \cdots a_n\right|^{1 + \varepsilon}}.
$$
-/
@[category research open, AMS 11]
theorem lang_waldschmidt_conjecture.variants.logarithmic (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ) (a : Fin n → ℕ) (b : Fin n → ℤ),
        (∀ j, 0 < a j) → (∀ j, b j ≠ 0) →
        (∑ j : Fin n, (b j : ℝ) * Real.log (a j)) ≠ 0 →
        |∑ j : Fin n, (b j : ℝ) * Real.log (a j)| ≥
          C * ((Finset.univ.sup fun j : Fin n => (b j).natAbs : ℕ) : ℝ) /
            ((∏ j : Fin n, (b j).natAbs * a j : ℕ) : ℝ) ^ (1 + ε) := by
  sorry

/-- Sanity check: the multiplicative product equals the exponential of the linear form in
logarithms. -/
@[category API, AMS 11]
theorem prod_zpow_eq_exp_sum_log {n : ℕ} (a : Fin n → ℕ) (b : Fin n → ℤ)
    (ha : ∀ j, 0 < a j) :
    (∏ j : Fin n, (a j : ℝ) ^ (b j)) =
      Real.exp (∑ j : Fin n, (b j : ℝ) * Real.log (a j)) := by
  rw [Real.exp_sum]
  refine Finset.prod_congr rfl fun j _ => ?_
  have haj : (0 : ℝ) < (a j : ℝ) := Nat.cast_pos.mpr (ha j)
  rw [← Real.rpow_intCast (a j : ℝ) (b j), Real.rpow_def_of_pos haj, mul_comm]

/-- Sanity check: the product is different from $1$ if and only if the linear form in
logarithms is non-zero. -/
@[category test, AMS 11]
theorem prod_zpow_ne_one_iff_sum_log_ne_zero {n : ℕ} (a : Fin n → ℕ) (b : Fin n → ℤ)
    (ha : ∀ j, 0 < a j) :
    (∏ j : Fin n, (a j : ℝ) ^ (b j)) ≠ 1 ↔
      (∑ j : Fin n, (b j : ℝ) * Real.log (a j)) ≠ 0 := by
  rw [prod_zpow_eq_exp_sum_log a b ha, ne_eq, Real.exp_eq_one_iff]

/-- Sanity check: the denominator in the Lang–Waldschmidt bound is strictly positive. -/
@[category test, AMS 11]
theorem denominator_pos {n : ℕ} (a : Fin n → ℕ) (b : Fin n → ℤ)
    (ha : ∀ j, 0 < a j) (hb : ∀ j, b j ≠ 0) (ε : ℝ) :
    0 < ((∏ j : Fin n, (b j).natAbs * a j : ℕ) : ℝ) ^ (1 + ε) := by
  apply Real.rpow_pos_of_pos
  exact_mod_cast Finset.prod_pos fun j _ =>
    Nat.mul_pos (Int.natAbs_pos.mpr (hb j)) (ha j)

/-- Sanity check: the $n = 1$ case of the Lang–Waldschmidt conjecture holds unconditionally
with constant $C = 1/2$. -/
@[category test, AMS 11]
theorem lang_waldschmidt_one_var (ε : ℝ) (hε : 0 < ε) (a : ℕ) (b : ℤ)
    (ha : 0 < a) (hb : b ≠ 0) (hne : (a : ℝ) ^ b ≠ 1) :
    |(a : ℝ) ^ b - 1| ≥
      (1 / 2 : ℝ) * (b.natAbs : ℝ) / ((b.natAbs * a : ℕ) : ℝ) ^ (1 + ε) := by
  have ha2 : 2 ≤ a := by
    by_contra h
    have ha1 : a = 1 := by omega
    subst ha1
    simp at hne
  have hba_ge_one : (1 : ℝ) ≤ ((b.natAbs * a : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (Int.natAbs_pos.mpr hb) ha
  have hpow : ((b.natAbs * a : ℕ) : ℝ) ≤ ((b.natAbs * a : ℕ) : ℝ) ^ (1 + ε) := by
    calc ((b.natAbs * a : ℕ) : ℝ)
        = ((b.natAbs * a : ℕ) : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ ((b.natAbs * a : ℕ) : ℝ) ^ (1 + ε) :=
          Real.rpow_le_rpow_of_exponent_le hba_ge_one (by linarith)
  have hden_pos : (0 : ℝ) < ((b.natAbs * a : ℕ) : ℝ) ^ (1 + ε) :=
    lt_of_lt_of_le (by linarith) hpow
  have hrhs : (1 / 2 : ℝ) * (b.natAbs : ℝ) / ((b.natAbs * a : ℕ) : ℝ) ^ (1 + ε) ≤ 1 / 2 := by
    rw [div_le_iff₀ hden_pos]
    have hba : (b.natAbs : ℝ) ≤ ((b.natAbs * a : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_mul_of_pos_right b.natAbs ha
    linarith
  have hlhs : (1 / 2 : ℝ) ≤ |(a : ℝ) ^ b - 1| := by
    have ha_real : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha2
    rcases lt_or_gt_of_ne hb with hneg | hpos
    · have hle : (a : ℝ) ^ b ≤ (a : ℝ) ^ (-1 : ℤ) :=
        zpow_le_zpow_right₀ (by linarith) (by omega)
      have hinv : (a : ℝ) ^ (-1 : ℤ) ≤ 1 / 2 := by
        rw [zpow_neg_one, one_div]
        exact inv_anti₀ (by norm_num) ha_real
      have hsub : (a : ℝ) ^ b - 1 ≤ -(1 / 2 : ℝ) := by linarith
      have : -(1 / 2 : ℝ) ≥ (a : ℝ) ^ b - 1 := hsub
      rw [abs_of_nonpos (by linarith)]
      linarith
    · have hge : (a : ℝ) ^ (1 : ℤ) ≤ (a : ℝ) ^ b :=
        zpow_le_zpow_right₀ (by linarith) (by omega)
      rw [zpow_one] at hge
      rw [abs_of_nonneg (by linarith)]
      linarith
  linarith

/-- Sanity check: concrete evaluation for $n = 2$, $a = (2, 3)$, $b = (3, -2)$ gives
$|2^3 \cdot 3^{-2} - 1| = 1/9$. -/
@[category test, AMS 11]
theorem concrete_two_three :
    |∏ j : Fin 2, ((![2, 3] j : ℕ) : ℝ) ^ (![3, -2] j : ℤ) - 1| = 1 / 9 := by
  simp [Fin.prod_univ_two]
  norm_num

end LangWaldschmidtConjecture
