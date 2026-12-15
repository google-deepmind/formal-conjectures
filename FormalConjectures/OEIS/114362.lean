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
# Numerator of $\zeta(4n)/\zeta(2n)^2$ (with $a(0)=2$ instead of $-2$)

The ratio $\zeta(4n)/\zeta(2n)^2$ for $n \ge 1$ is the rational number
$$ Q_n = -2 \frac{B_{4n}}{B_{2n}^2 \binom{4n}{2n}} $$
where $B_k$ is the $k$-th Bernoulli number. The sequence $a(n)$ is the numerator of $Q_n$,
with $a(0)$ defined as $2$.

*References:*
- [A114362](https://oeis.org/A114362)
-/

@[expose] public section

namespace OeisA114362

open scoped Nat Real
open Filter
open Complex

/--
The primary defining sequence `a`.
Numerator of $\zeta(4n)/\zeta(2n)^2$ (with $a(0)=2$ instead of $-2$).
-/
noncomputable def a (n : ℕ) : ℕ :=
  if n = 0 then
    2
  else
    let b4n : ℚ := bernoulli (4 * n)
    let b2n : ℚ := bernoulli (2 * n)
    let binomQn : ℚ := ↑(Nat.choose (4 * n) (2 * n))
    let qN : ℚ := -2 * b4n / (b2n * b2n * binomQn)
    qN.num.natAbs

@[category test, AMS 11]
theorem a_0 : a 0 = 2 := by
  congr

@[category test, AMS 11]
theorem a_1 : a 1 = 2 := by
  simp_all [a]
  norm_num only [bernoulli_eq_bernoulli'_of_ne_one, bernoulli'_four, bernoulli'_two, Nat.choose]

@[category test, AMS 11]
theorem a_2 : a 2 = 6 := by
  delta a
  norm_num +decide
    [bernoulli_eq_bernoulli'_of_ne_one, bernoulli'_eq_zero_of_odd, Int.natAbs_eq_iff, Nat.choose]
  rw [bernoulli'_def]
  have α := sum_bernoulli'
  norm_num only
    [←eq_sub_of_add_eq' (α _ ▸ Finset.sum_range_succ _ _).symm ▸ mul_div_cancel_left₀ _,
      Finset.sum_range_succ, or_false, or_true, Nat.choose]

@[category test, AMS 11]
theorem a_3 : a 3 = 691 := by
  delta and a
  norm_num [bernoulli_eq_bernoulli'_of_ne_one, two_mul, Nat.cast_choose]
  rw [bernoulli'_def, bernoulli'_def]
  have := sum_bernoulli'
  have R M := this (M+1) ▸ Finset.sum_range_succ _ _
  norm_num only
    [Nat.choose, ←sub_eq_of_eq_add' (R _) ▸ mul_div_cancel_left₀ _, Finset.sum_range_succ]

/--
Conjecture: if an integer $n > 1$ is odd, then $\zeta(2n)/\zeta(n)^2$ is irrational.
Cf. W. Kohnen (link) and my conjecture in A348829. - Thomas Ordowski, Jan 05 2022
-/
@[category research open, AMS 11]
theorem conjecture1 (n : ℕ) (hn_gt_one : 1 < n) (hn_odd : Odd n) :
    Irrational ((riemannZeta (2 * n : ℂ) / (riemannZeta (n : ℂ)) ^ 2).re) := by
  sorry

/--
Assuming $\pi$ and the odd zeta values $\zeta(3), \zeta(5), \dots$ are algebraically independent
over $\overline{\mathbb{Q}}$, the ratio $\operatorname{Re}(\zeta(2n)/\zeta(n)^2)$ is irrational
for every odd integer $n > 1$.
-/
@[category research solved, AMS 11]
theorem conjecture1.variants.of_algebraicIndependent_pi_oddZeta
    (hind : AlgebraicIndependent (algebraicClosure ℚ ℂ) (fun
      | (none : Option ℕ) => (Real.pi : ℂ)
      | some j => riemannZeta (2 * j + 3)))
    (n : ℕ) (hn_gt_one : 1 < n) (hn_odd : Odd n) :
    Irrational ((riemannZeta (2 * n : ℂ) / (riemannZeta (n : ℂ)) ^ 2).re) := by
  rcases hn_odd with ⟨k, rfl⟩
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, by omega⟩
  set N : ℕ := 2 * m + 3
  have hN_eq : 2 * (m + 1) + 1 = N := by omega
  rw [hN_eq]
  intro ⟨q, hq⟩
  have hzeta_real : ∀ {r : ℕ}, 1 < r →
      riemannZeta (r : ℂ) = ((∑' j : ℕ, (1 : ℝ) / (j : ℝ) ^ r : ℝ) : ℂ) := fun hr => by
    rw [zeta_nat_eq_tsum_of_gt_one hr, Complex.ofReal_tsum]
    congr 1; ext j; push_cast; rfl
  have hratio_ofReal : (((riemannZeta (2 * (N : ℂ)) / (riemannZeta (N : ℂ)) ^ 2).re : ℝ) : ℂ) =
      riemannZeta (2 * (N : ℂ)) / (riemannZeta (N : ℂ)) ^ 2 := by
    have h1 := hzeta_real (r := N) (by omega)
    have h2 : riemannZeta (2 * (N : ℂ)) = ((∑' j : ℕ, (1 : ℝ) / (j : ℝ) ^ (2 * N) : ℝ) : ℂ) := by
      have hcast : (2 * (N : ℂ)) = ((2 * N : ℕ) : ℂ) := by push_cast; rfl
      rw [hcast]; exact hzeta_real (by omega)
    rw [h1, h2]
    set r1 : ℝ := ∑' j : ℕ, (1 : ℝ) / (j : ℝ) ^ N
    set r2 : ℝ := ∑' j : ℕ, (1 : ℝ) / (j : ℝ) ^ (2 * N)
    have hdiv : ((r2 : ℂ) / (r1 : ℂ) ^ 2) = ((r2 / r1 ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [hdiv, Complex.ofReal_re]
  have hratio : riemannZeta (2 * (N : ℂ)) / (riemannZeta (N : ℂ)) ^ 2 = (q : ℂ) := by
    rw [← hratio_ofReal, ← hq]; simp
  have hzetaN_ne : riemannZeta (N : ℂ) ≠ 0 :=
    riemannZeta_ne_zero_of_one_le_re (by simp [N]; linarith)
  have hzeta2N_ne : riemannZeta (2 * (N : ℂ)) ≠ 0 :=
    riemannZeta_ne_zero_of_one_le_re (by simp [N]; linarith)
  have hrel : riemannZeta (2 * (N : ℂ)) = (q : ℂ) * (riemannZeta (N : ℂ)) ^ 2 :=
    (div_eq_iff (pow_ne_zero 2 hzetaN_ne)).mp hratio
  let c : ℚ := (-1 : ℚ) ^ (N + 1) * (2 : ℚ) ^ (2 * N - 1) * bernoulli (2 * N) / ((2 * N)! : ℚ)
  have heuler : riemannZeta (2 * (N : ℂ)) = (c : ℂ) * (Real.pi : ℂ) ^ (2 * N) := by
    rw [riemannZeta_two_mul_nat (k := N) (by omega)]; dsimp only [c]; push_cast; ring
  have hc_ne : c ≠ 0 := fun hc0 => hzeta2N_ne (by rw [heuler, hc0]; simp)
  let qbar := algebraicClosure ℚ ℂ
  let f : Option ℕ → ℂ := fun
    | none => (Real.pi : ℂ)
    | some j => riemannZeta (2 * j + 3)
  let P : MvPolynomial (Option ℕ) qbar :=
    MvPolynomial.C (algebraMap ℚ qbar c) * (MvPolynomial.X (none : Option ℕ)) ^ (2 * N) -
      MvPolynomial.C (algebraMap ℚ qbar q) * (MvPolynomial.X (some m)) ^ 2
  have hP_eval : MvPolynomial.aeval f P = 0 := by
    have hcast_qbar : ∀ r : ℚ, (algebraMap qbar ℂ) (algebraMap ℚ qbar r) = (r : ℂ) := fun r => by
      rw [← IsScalarTower.algebraMap_apply ℚ qbar ℂ, eq_ratCast]
    have hfm : f (some m) = riemannZeta (N : ℂ) := by
      dsimp only [f, N]; congr 1; push_cast; ring
    simp only [P, map_sub, map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
      hcast_qbar, hfm]
    change (c : ℂ) * (Real.pi : ℂ) ^ (2 * N) - (q : ℂ) * (riemannZeta (N : ℂ)) ^ 2 = 0
    rw [← heuler, hrel, sub_self]
  have hP_zero : P = 0 := (algebraicIndependent_iff.mp hind) P hP_eval
  have heval1 := congrArg
    (MvPolynomial.eval (fun | (none : Option ℕ) => (1 : qbar) | some _ => 0)) hP_zero
  simp only [P, map_sub, map_mul, map_pow, map_zero, MvPolynomial.eval_C, MvPolynomial.eval_X,
    one_pow, mul_one, zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero] at heval1
  exact hc_ne ((algebraMap ℚ qbar).injective (by simpa using heval1))

/-- `t n` is used in the second conjecture. -/
noncomputable def t (n : ℕ) : ℝ :=
  (riemannZeta (2 * (n : ℂ))).re / ((riemannZeta (n : ℂ)).re ^ 2)

set_option linter.style.formal_proof_palomar false in
/--
Conjecture:
$\frac{1 - t(n)}{1 + t(n)} = \frac{1}{2^n} + \frac{1}{3^n} + \frac{1}{5^n} + \frac{1}{7^n} +
  O(\frac{1}{11^n})$,
where $t(n) = \zeta(2n)/\zeta(n)^2$. Cf. A348829. - Thomas Ordowski, Nov 13 2022
-/
@[category research solved, AMS 11, formal_proof using formal_conjectures at
"https://github.com/chy4pro/formal-conjectures/blob/872759d0b464254d868f107fe7f9cf762900f57d/FormalConjectures/OEIS/114362.lean#L646"]
theorem conjecture2 :
    (fun n : ℕ => (1 - t n) / (1 + t n) -
      (1 / (2:ℝ)^n + 1 / (3:ℝ)^n + 1 / (5:ℝ)^n + 1 / (7:ℝ)^n))
      =O[atTop] (fun n : ℕ => 1 / (11:ℝ)^n) := by
  sorry

end OeisA114362
