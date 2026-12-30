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
# Chowla's Conjecture on Correlations of the Liouville Function

For $n \ge 1$, the Liouville function $\lambda(n) = (-1)^{\Omega(n)}$
(`ArithmeticFunction.liouville`) records the parity of the prime-factor count $\Omega(n)$ with
multiplicity. In [Ch65, p. 96], Sarvadaman Chowla conjectured that $\sum_{n=1}^N \lambda(f(n)) =
o(N)$ for every integer polynomial $f(x) \in \mathbb{Z}[x]$ not of the form $c g(x)^2$. Specializing
to products of distinct linear factors $f(x) = \prod_{i=1}^k (x + h_i)$ yields the linear-shift
correlation conjecture formalized here: for every $k \ge 1$ and any injective tuple of nonnegative
shifts $h_1, \dots, h_k$, the Cesàro average $\frac{1}{N} \sum_{n=1}^N \prod_{i=1}^k \lambda(n +
h_i)$ tends to $0$ as $N \to \infty$. Wikipedia's *Nilsequence* article mentions Chowla's conjecture
qualitatively via its nilsequence equivalence without giving the correlation formula; the statements
below follow [Ch65], Matomäki–Radziwiłł–Tao [MRT15], and Tao [Ta16].

Vojdanovski [Vo26] proved the linear-shift conjecture for every fixed positive order. By contrast,
the *reflected* (additive-convolution / Goldbach-type) binary correlation
$\frac{1}{N} \sum_{n=1}^{N-1} \lambda(n)\lambda(N - n) \to 0$, in which the shift $N$ grows with the
summation range rather than remaining fixed, remains open for individual $N$ (though its Cesàro and
mean-square averages over $N \le 2X$ vanish via one-point cancellation and $L^2$ Parseval duality
with shifted correlations).

*References:*
- [Ch65] S. Chowla, *The Riemann Hypothesis and Hilbert's Tenth Problem*, Gordon and Breach,
  New York, 1965, p. 96.
- [MRT15] K. Matomäki, M. Radziwiłł, and T. Tao, *An averaged form of Chowla's conjecture*,
  Algebra & Number Theory **9** (2015), no. 9, 2167–2196.
- [Ta16] T. Tao, *The logarithmically averaged Chowla and Elliott conjectures for two-point
  correlations*, Forum Math. Pi **4** (2016), e8, 1–36.
- [La09] E. Landau, *Handbuch der Lehre von der Verteilung der Primzahlen*, Vol. 2, Teubner,
  Leipzig, 1909, §157.
- [Vo26] Vlado Vojdanovski, [*Ordinary Chowla correlations of all orders*](https://hexagonmath.org/2612.02033v2),
  Theorem 1, 2026.
- [Wikipedia: Nilsequence](https://en.wikipedia.org/wiki/Nilsequence#Equivalent_form_for_averaged_Chowla_and_Sarnak_conjectures)
-/

@[expose] public section

namespace ChowlaLiouvilleConjecture

/-- **Chowla's Conjecture** [Ch65, p. 96]: for every $k \ge 1$ and every injective shift tuple
`h : Fin k → ℕ`, the Cesàro average $\frac{1}{N} \sum_{n=1}^N \prod_{i < k} \lambda(n + h_i)$
tends to $0$ as $N \to \infty$. This linear-shift correlation is the special case
$f(x) = \prod_{i < k} (x + h_i)$ of Chowla's polynomial conjecture [Ch65]. The hypothesis `1 ≤ k`
excludes the empty product $1$, and injectivity excludes repeated factors $\lambda(n + h)^2 = 1$.

This follows from Vojdanovski [Vo26, Theorem 1] with $a_i = 1$, $b_i = h_i$ and $c(n) = 1$.
The unconditional Lean theorem `OrdinaryChowla.shifts` applies to the finite set of values of
$h$. Injectivity lets us index its product by $i < k$. -/
@[category research solved, AMS 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-18-000089&version=2"]
theorem chowla_liouville_conjecture (k : ℕ) (hk : 1 ≤ k) (h : Fin k → ℕ)
    (hh : Function.Injective h) :
    Filter.Tendsto
      (fun N : ℕ ↦
        (∑ n ∈ Finset.Icc 1 N, ∏ i : Fin k, (ArithmeticFunction.liouville (n + h i) : ℝ)) /
          (N : ℝ))
      Filter.atTop (nhds 0) := by
  sorry

/-- **One-Point Liouville Average** [La09]: the $k = 1$ case
$\frac{1}{N} \sum_{n=1}^N \lambda(n) \to 0$, equivalent to PNT. -/
@[category textbook, AMS 11]
theorem chowla_liouville_conjecture.variants.one_point :
    Filter.Tendsto
      (fun N : ℕ ↦ (∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.liouville n : ℝ)) / (N : ℝ))
      Filter.atTop (nhds 0) := by
  sorry

/-- **Shift-Averaged Two-Point Chowla Theorem** [MRT15, Theorem 1.1, eq. (1-3)]: the average over
shifts $1 \le h \le H$ of $\left|\frac{1}{N} \sum_{n=1}^N \lambda(n)\lambda(n + h)\right|$ becomes
arbitrarily small for sufficiently large $H$ and $N$. Because `∀ᶠ H, ∀ᶠ N` lets the threshold for
$N$ depend on $H$, this fixed-$H$-threshold statement is weaker than [MRT15]'s uniform bound across
growing scales $H = H(N) \le N$ (see `averaged_two_point_uniform`). -/
@[category research solved, AMS 11]
theorem chowla_liouville_conjecture.variants.averaged_two_point (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ H : ℕ in Filter.atTop, ∀ᶠ N : ℕ in Filter.atTop,
      (∑ h ∈ Finset.Icc 1 H,
        |∑ n ∈ Finset.Icc 1 N,
          (ArithmeticFunction.liouville n * ArithmeticFunction.liouville (n + h) : ℝ)| /
            (N : ℝ)) / (H : ℝ) < ε := by
  sorry

/-- **Uniform Shift-Averaged Two-Point Chowla Theorem** [MRT15, Theorem 1.1, eq. (1-3)]: for any
shift scale `H : ℕ → ℕ` with $H(N) \to \infty$ and $H(N) \le N$ eventually, the average over
$1 \le h \le H(N)$ of $\left|\frac{1}{N} \sum_{n=1}^N \lambda(n)\lambda(n + h)\right|$ tends to $0$
as $N \to \infty$. -/
@[category research solved, AMS 11]
theorem chowla_liouville_conjecture.variants.averaged_two_point_uniform
    (H : ℕ → ℕ) (hH_top : Filter.Tendsto H Filter.atTop Filter.atTop)
    (hH_le : ∀ᶠ N : ℕ in Filter.atTop, H N ≤ N) :
    Filter.Tendsto
      (fun N : ℕ ↦
        (∑ h ∈ Finset.Icc 1 (H N),
          |∑ n ∈ Finset.Icc 1 N,
            (ArithmeticFunction.liouville n * ArithmeticFunction.liouville (n + h) : ℝ)| /
              (N : ℝ)) / (H N : ℝ))
      Filter.atTop (nhds 0) := by
  sorry

/-- **Logarithmically Averaged Two-Point Chowla Theorem** [Ta16]: for every shift $a \ge 1$,
$\frac{1}{\log N} \sum_{n=1}^N \frac{\lambda(n)\lambda(n + a)}{n} \to 0$ as $N \to \infty$. -/
@[category research solved, AMS 11]
theorem chowla_liouville_conjecture.variants.logarithmic_two_point (a : ℕ) (ha : 1 ≤ a) :
    Filter.Tendsto
      (fun N : ℕ ↦
        (∑ n ∈ Finset.Icc 1 N,
          (ArithmeticFunction.liouville n * ArithmeticFunction.liouville (n + a) : ℝ) / (n : ℝ)) /
            Real.log (N : ℝ))
      Filter.atTop (nhds 0) := by
  sorry

/-- **Reflected (Additive-Convolution) Two-Point Chowla Conjecture**: for growing $N \to \infty$,
the reflected binary Liouville correlation $\frac{1}{N} \sum_{n=1}^{N-1} \lambda(n)\lambda(N - n)$
tends to $0$. Unlike `chowla_liouville_conjecture`, the additive target $N$ varies simultaneously
with the summation range. -/
@[category research open, AMS 11]
theorem chowla_liouville_conjecture.variants.reflected_two_point :
    Filter.Tendsto
      (fun N : ℕ ↦
        (∑ n ∈ Finset.Icc 1 (N - 1),
          (ArithmeticFunction.liouville n * ArithmeticFunction.liouville (N - n) : ℝ)) /
            (N : ℝ))
      Filter.atTop (nhds 0) := by
  sorry

/-- **Even-Target Reflected Two-Point Chowla Conjecture**: along even targets $N = 2m$,
$\frac{1}{2m} \sum_{n=1}^{2m-1} \lambda(n)\lambda(2m - n) \to 0$ as $m \to \infty$. -/
@[category research open, AMS 11]
theorem chowla_liouville_conjecture.variants.reflected_even_two_point :
    Filter.Tendsto
      (fun m : ℕ ↦
        (∑ n ∈ Finset.Icc 1 (2 * m - 1),
          (ArithmeticFunction.liouville n * ArithmeticFunction.liouville (2 * m - n) : ℝ)) /
            ((2 * m : ℕ) : ℝ))
      Filter.atTop (nhds 0) := by
  sorry

/-- The full reflected two-point conjecture implies its restriction to even targets $N = 2m$. -/
@[category test, AMS 11]
theorem chowla_liouville_conjecture.test.reflected_even_of_reflected
    (h : type_of% chowla_liouville_conjecture.variants.reflected_two_point) :
    type_of% chowla_liouville_conjecture.variants.reflected_even_two_point :=
  h.comp (Filter.tendsto_id.const_mul_atTop' (by positivity))

/-- Box-truncated reflected Liouville convolution
$R_X(N) = \sum_{\substack{1 \le a, b \le X \\ a + b = N}} \lambda(a)\lambda(b)$. -/
noncomputable def boxReflectedLiouville (X N : ℕ) : ℝ :=
  ∑ a ∈ Finset.Icc 1 X, ∑ b ∈ Finset.Icc 1 X,
    if a + b = N then
      (ArithmeticFunction.liouville a : ℝ) * (ArithmeticFunction.liouville b : ℝ)
    else 0

/-- Box-truncated linear-shift Liouville correlation
$S_X(h) = \sum_{n=1}^{X - h} \lambda(n)\lambda(n + h)$. -/
noncomputable def boxShiftedLiouville (X h : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 (X - h),
    (ArithmeticFunction.liouville n : ℝ) * (ArithmeticFunction.liouville (n + h) : ℝ)

/-- Summing the box-truncated reflected Liouville correlations across $2 \le N \le 2X$ factors
identically as $\left(\sum_{n=1}^X \lambda(n)\right)^2$. -/
@[category API, AMS 11]
theorem sum_boxReflectedLiouville_eq_sq (X : ℕ) :
    (∑ N ∈ Finset.Icc 2 (2 * X), boxReflectedLiouville X N) =
      (∑ n ∈ Finset.Icc 1 X, (ArithmeticFunction.liouville n : ℝ)) ^ 2 := by
  unfold boxReflectedLiouville
  rw [Finset.sum_comm]
  trans (∑ a ∈ Finset.Icc 1 X, ∑ b ∈ Finset.Icc 1 X,
    (ArithmeticFunction.liouville a : ℝ) * (ArithmeticFunction.liouville b : ℝ))
  · refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b hb => ?_
    simp only [Finset.mem_Icc] at ha hb
    have hmem : a + b ∈ Finset.Icc 2 (2 * X) := by
      simp only [Finset.mem_Icc]; omega
    rw [Finset.sum_ite_eq (Finset.Icc 2 (2 * X)) (a + b)
      (fun _ => (ArithmeticFunction.liouville a : ℝ) * (ArithmeticFunction.liouville b : ℝ)),
      ite_eq_left hmem]
  · rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.mul_sum]

/-- The one-point Liouville average ($\frac{1}{X} \sum_{n \le X} \lambda(n) \to 0$) implies Cesàro
vanishing $\frac{1}{X^2} \sum_{N=2}^{2X} R_X(N) \to 0$ of box-truncated reflected correlations. -/
@[category test, AMS 11]
theorem chowla_liouville_conjecture.test.cesaro_boxReflected_of_one_point
    (hone : type_of% chowla_liouville_conjecture.variants.one_point) :
    Filter.Tendsto
      (fun X : ℕ ↦ (∑ N ∈ Finset.Icc 2 (2 * X), boxReflectedLiouville X N) / ((X : ℝ) ^ 2))
      Filter.atTop (nhds 0) := by
  have hsq : Filter.Tendsto
      (fun X : ℕ ↦
        ((∑ n ∈ Finset.Icc 1 X, (ArithmeticFunction.liouville n : ℝ)) / (X : ℝ)) ^ 2)
      Filter.atTop (nhds (0 ^ 2)) := hone.pow 2
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hsq
  refine hsq.congr fun X => ?_
  rw [sum_boxReflectedLiouville_eq_sq, div_pow]

/-- Summing $\lambda(a_1)\lambda(a_2)$ over pairs $(a_1, a_2) \in [1, X]^2$ at fixed difference
$a_1 + h = a_2$ ($1 \le h \le X - 1$) yields `boxShiftedLiouville X h`. -/
@[category API, AMS 11]
theorem pair_diff_sum_eq_boxShiftedLiouville (X h : ℕ)
    (hh : h ∈ Finset.Icc 1 (X - 1)) :
    (∑ a1 ∈ Finset.Icc 1 X, ∑ a2 ∈ Finset.Icc 1 X,
        if a1 + h = a2 then
          (ArithmeticFunction.liouville a1 : ℝ) * (ArithmeticFunction.liouville a2 : ℝ)
        else 0) = boxShiftedLiouville X h := by
  simp only [Finset.mem_Icc] at hh
  unfold boxShiftedLiouville
  have hsplit : Finset.Icc 1 X = Finset.Icc 1 (X - h) ∪ Finset.Icc (X - h + 1) X := by
    ext a; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  have hdisj : Disjoint (Finset.Icc 1 (X - h)) (Finset.Icc (X - h + 1) X) := by
    rw [Finset.disjoint_left]; intro a ha1 ha2
    simp only [Finset.mem_Icc] at ha1 ha2; omega
  nth_rw 1 [hsplit]
  rw [Finset.sum_union hdisj]
  have htail : (∑ a1 ∈ Finset.Icc (X - h + 1) X, ∑ a2 ∈ Finset.Icc 1 X,
      if a1 + h = a2 then
        (ArithmeticFunction.liouville a1 : ℝ) * (ArithmeticFunction.liouville a2 : ℝ)
      else 0) = 0 := by
    refine Finset.sum_eq_zero fun a1 ha1 => Finset.sum_eq_zero fun a2 ha2 => ?_
    simp only [Finset.mem_Icc] at ha1 ha2
    have hne : a1 + h ≠ a2 := by omega
    simp [hne]
  rw [htail, add_zero]
  refine Finset.sum_congr rfl fun a1 ha1 => ?_
  simp only [Finset.mem_Icc] at ha1
  have hmem2 : a1 + h ∈ Finset.Icc 1 X := by simp only [Finset.mem_Icc]; omega
  rw [Finset.sum_ite_eq (Finset.Icc 1 X) (a1 + h)
    (fun a2 => (ArithmeticFunction.liouville a1 : ℝ) * (ArithmeticFunction.liouville a2 : ℝ)),
    ite_eq_left hmem2]

/-- **Reflected-to-Shifted $L^2$ Parseval Duality**: for every box size $X \in \mathbb{N}$,
$\sum_{N=2}^{2X} R_X(N)^2 = \left(\sum_{n=1}^X \lambda(n)^2\right)^2 + 2\sum_{h=1}^{X-1} S_X(h)^2$,
expressing the mean-square of reflected correlations in terms of fixed-shift correlations. -/
@[category API, AMS 11]
theorem sum_sq_boxReflectedLiouville_eq_shift_parseval (X : ℕ) :
    (∑ N ∈ Finset.Icc 2 (2 * X), (boxReflectedLiouville X N) ^ 2) =
      (∑ n ∈ Finset.Icc 1 X, (ArithmeticFunction.liouville n : ℝ) ^ 2) ^ 2 +
        2 * ∑ h ∈ Finset.Icc 1 (X - 1), (boxShiftedLiouville X h) ^ 2 := by
  let f : ℕ → ℝ := fun n => (ArithmeticFunction.liouville n : ℝ)
  have hquad : (∑ N ∈ Finset.Icc 2 (2 * X), (boxReflectedLiouville X N) ^ 2) =
      ∑ a1 ∈ Finset.Icc 1 X, ∑ a2 ∈ Finset.Icc 1 X,
        ∑ b1 ∈ Finset.Icc 1 X, ∑ b2 ∈ Finset.Icc 1 X,
          if a1 + b1 = a2 + b2 then f a1 * f b1 * (f a2 * f b2) else 0 := by
    have hexp : ∀ N ∈ Finset.Icc 2 (2 * X), (boxReflectedLiouville X N) ^ 2 =
        ∑ a1 ∈ Finset.Icc 1 X, ∑ a2 ∈ Finset.Icc 1 X,
          ∑ b1 ∈ Finset.Icc 1 X, ∑ b2 ∈ Finset.Icc 1 X,
            if a1 + b1 = N ∧ a2 + b2 = N then f a1 * f b1 * (f a2 * f b2) else 0 := by
      intro N _
      unfold boxReflectedLiouville
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a1 _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a2 _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b1 _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b2 _ => ?_
      by_cases h1 : a1 + b1 = N <;> by_cases h2 : a2 + b2 = N <;> simp [f, h1, h2]
    rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a1 ha1 => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a2 ha2 => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b1 hb1 => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b2 hb2 => ?_
    simp only [Finset.mem_Icc] at ha1 ha2 hb1 hb2
    by_cases heq : a1 + b1 = a2 + b2
    · have hmem : a1 + b1 ∈ Finset.Icc 2 (2 * X) := by simp only [Finset.mem_Icc]; omega
      have hcongr : (∑ x ∈ Finset.Icc 2 (2 * X),
          if a1 + b1 = x ∧ a2 + b2 = x then f a1 * f b1 * (f a2 * f b2) else 0) =
          ∑ x ∈ Finset.Icc 2 (2 * X),
            if a1 + b1 = x then f a1 * f b1 * (f a2 * f b2) else 0 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx : a1 + b1 = x
        · have hx2 : a2 + b2 = x := by omega
          simp [hx, hx2]
        · simp [hx]
      rw [ite_eq_left heq, hcongr, Finset.sum_ite_eq, ite_eq_left hmem]
    · rw [ite_eq_right heq]
      refine Finset.sum_eq_zero fun x _ => ?_
      by_cases hx : a1 + b1 = x
      · have hx2 : a2 + b2 ≠ x := by omega
        simp [hx, hx2]
      · simp [hx]
  rw [hquad]
  have hpart : ∀ a1 ∈ Finset.Icc 1 X, ∀ a2 ∈ Finset.Icc 1 X,
      (∑ b1 ∈ Finset.Icc 1 X, ∑ b2 ∈ Finset.Icc 1 X,
          if a1 + b1 = a2 + b2 then f a1 * f b1 * (f a2 * f b2) else 0) =
        (if a1 = a2 then f a1 * f a2 * (∑ b ∈ Finset.Icc 1 X, f b ^ 2) else 0) +
        (∑ h ∈ Finset.Icc 1 (X - 1),
          if a1 + h = a2 then (f a1 * f a2) * boxShiftedLiouville X h else 0) +
        (∑ h ∈ Finset.Icc 1 (X - 1),
          if a2 + h = a1 then (f a1 * f a2) * boxShiftedLiouville X h else 0) := by
    intro a1 ha1 a2 ha2
    simp only [Finset.mem_Icc] at ha1 ha2
    rcases lt_trichotomy a1 a2 with hlt | rfl | hgt
    · have hne : ¬(a1 = a2) := by omega
      have hno_rev : ∀ h ∈ Finset.Icc 1 (X - 1), ¬(a2 + h = a1) := by
        intro h hh; simp only [Finset.mem_Icc] at hh; omega
      have hsum_rev : (∑ h ∈ Finset.Icc 1 (X - 1),
          if a2 + h = a1 then (f a1 * f a2) * boxShiftedLiouville X h else 0) = 0 :=
        Finset.sum_eq_zero fun h hh => ite_eq_right (hno_rev h hh)
      let h0 : ℕ := a2 - a1
      have hh0 : h0 ∈ Finset.Icc 1 (X - 1) := by simp only [Finset.mem_Icc, h0]; omega
      have hsum_fwd : (∑ h ∈ Finset.Icc 1 (X - 1),
          if a1 + h = a2 then (f a1 * f a2) * boxShiftedLiouville X h else 0) =
          (f a1 * f a2) * boxShiftedLiouville X h0 := by
        have hrew : ∀ h ∈ Finset.Icc 1 (X - 1),
            (if a1 + h = a2 then (f a1 * f a2) * boxShiftedLiouville X h else 0) =
              if h0 = h then (f a1 * f a2) * boxShiftedLiouville X h0 else 0 := by
          intro h _
          by_cases he : h0 = h
          · subst he; have ha : a1 + h0 = a2 := by omega
            simp [ha]
          · have ha : a1 + h ≠ a2 := by omega
            simp [he, ha]
        rw [Finset.sum_congr rfl hrew, Finset.sum_ite_eq, ite_eq_left hh0]
      rw [ite_eq_right hne, zero_add, hsum_rev, add_zero, hsum_fwd]
      trans (f a1 * f a2) * (∑ b2 ∈ Finset.Icc 1 X, ∑ b1 ∈ Finset.Icc 1 X,
          if b2 + h0 = b1 then f b2 * f b1 else 0)
      · rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b2 _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b1 _ => ?_
        by_cases hb : b2 + h0 = b1
        · have hab : a1 + b1 = a2 + b2 := by omega
          rw [ite_eq_left hab, ite_eq_left hb]; ring
        · have hab : a1 + b1 ≠ a2 + b2 := by omega
          rw [ite_eq_right hab, ite_eq_right hb, mul_zero]
      · rw [pair_diff_sum_eq_boxShiftedLiouville X h0 hh0]
    · have hno1 : ∀ h ∈ Finset.Icc 1 (X - 1), ¬(a1 + h = a1) := by
        intro h hh; simp only [Finset.mem_Icc] at hh; omega
      have hsum1 : (∑ h ∈ Finset.Icc 1 (X - 1),
          if a1 + h = a1 then (f a1 * f a1) * boxShiftedLiouville X h else 0) = 0 :=
        Finset.sum_eq_zero fun h hh => ite_eq_right (hno1 h hh)
      rw [ite_eq_left rfl, hsum1, add_zero, add_zero, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b1 hb1 => ?_
      have hcongr : (∑ b2 ∈ Finset.Icc 1 X,
          if a1 + b1 = a1 + b2 then f a1 * f b1 * (f a1 * f b2) else 0) =
          ∑ b2 ∈ Finset.Icc 1 X, if b1 = b2 then f a1 * f a1 * f b1 ^ 2 else 0 := by
        refine Finset.sum_congr rfl fun b2 _ => ?_
        by_cases hb : b1 = b2
        · subst hb; simp; ring
        · have hab : a1 + b1 ≠ a1 + b2 := by omega
          rw [ite_eq_right hab, ite_eq_right hb]
      rw [hcongr, Finset.sum_ite_eq, ite_eq_left hb1]
    · have hne : ¬(a1 = a2) := by omega
      have hno_fwd : ∀ h ∈ Finset.Icc 1 (X - 1), ¬(a1 + h = a2) := by
        intro h hh; simp only [Finset.mem_Icc] at hh; omega
      have hsum_fwd : (∑ h ∈ Finset.Icc 1 (X - 1),
          if a1 + h = a2 then (f a1 * f a2) * boxShiftedLiouville X h else 0) = 0 :=
        Finset.sum_eq_zero fun h hh => ite_eq_right (hno_fwd h hh)
      let h0 : ℕ := a1 - a2
      have hh0 : h0 ∈ Finset.Icc 1 (X - 1) := by simp only [Finset.mem_Icc, h0]; omega
      have hsum_rev : (∑ h ∈ Finset.Icc 1 (X - 1),
          if a2 + h = a1 then (f a1 * f a2) * boxShiftedLiouville X h else 0) =
          (f a1 * f a2) * boxShiftedLiouville X h0 := by
        have hrew : ∀ h ∈ Finset.Icc 1 (X - 1),
            (if a2 + h = a1 then (f a1 * f a2) * boxShiftedLiouville X h else 0) =
              if h0 = h then (f a1 * f a2) * boxShiftedLiouville X h0 else 0 := by
          intro h _
          by_cases he : h0 = h
          · subst he; have ha : a2 + h0 = a1 := by omega
            simp [ha]
          · have ha : a2 + h ≠ a1 := by omega
            simp [he, ha]
        rw [Finset.sum_congr rfl hrew, Finset.sum_ite_eq, ite_eq_left hh0]
      rw [ite_eq_right hne, zero_add, hsum_fwd, zero_add, hsum_rev]
      trans (f a1 * f a2) * (∑ b1 ∈ Finset.Icc 1 X, ∑ b2 ∈ Finset.Icc 1 X,
          if b1 + h0 = b2 then f b1 * f b2 else 0)
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b1 _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b2 _ => ?_
        by_cases hb : b1 + h0 = b2
        · have hab : a1 + b1 = a2 + b2 := by omega
          rw [ite_eq_left hab, ite_eq_left hb]; ring
        · have hab : a1 + b1 ≠ a2 + b2 := by omega
          rw [ite_eq_right hab, ite_eq_right hb, mul_zero]
      · rw [pair_diff_sum_eq_boxShiftedLiouville X h0 hh0]
  rw [Finset.sum_congr rfl fun a1 ha1 => Finset.sum_congr rfl fun a2 ha2 => hpart a1 ha1 a2 ha2]
  simp only [Finset.sum_add_distrib]
  have hdiag : (∑ a1 ∈ Finset.Icc 1 X, ∑ a2 ∈ Finset.Icc 1 X,
      if a1 = a2 then f a1 * f a2 * (∑ b ∈ Finset.Icc 1 X, f b ^ 2) else 0) =
      (∑ n ∈ Finset.Icc 1 X, f n ^ 2) ^ 2 := by
    trans (∑ a1 ∈ Finset.Icc 1 X, f a1 ^ 2 * (∑ b ∈ Finset.Icc 1 X, f b ^ 2))
    · refine Finset.sum_congr rfl fun a1 ha1 => ?_
      rw [Finset.sum_ite_eq, ite_eq_left ha1]; ring
    · rw [← Finset.sum_mul, sq]
  have hupper : (∑ a1 ∈ Finset.Icc 1 X, ∑ a2 ∈ Finset.Icc 1 X,
      ∑ h ∈ Finset.Icc 1 (X - 1),
        if a1 + h = a2 then (f a1 * f a2) * boxShiftedLiouville X h else 0) =
      ∑ h ∈ Finset.Icc 1 (X - 1), (boxShiftedLiouville X h) ^ 2 := by
    trans (∑ h ∈ Finset.Icc 1 (X - 1),
      (∑ a1 ∈ Finset.Icc 1 X, ∑ a2 ∈ Finset.Icc 1 X,
        if a1 + h = a2 then f a1 * f a2 else 0) * boxShiftedLiouville X h)
    · trans (∑ h ∈ Finset.Icc 1 (X - 1), ∑ a1 ∈ Finset.Icc 1 X, ∑ a2 ∈ Finset.Icc 1 X,
        if a1 + h = a2 then (f a1 * f a2) * boxShiftedLiouville X h else 0)
      · rw [Finset.sum_congr rfl fun _ _ => Finset.sum_comm]
        exact Finset.sum_comm
      · refine Finset.sum_congr rfl fun h _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a1 _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a2 _ => ?_
        split_ifs <;> ring
    · refine Finset.sum_congr rfl fun h hh => ?_
      rw [pair_diff_sum_eq_boxShiftedLiouville X h hh, sq]
  have hlower : (∑ a1 ∈ Finset.Icc 1 X, ∑ a2 ∈ Finset.Icc 1 X,
      ∑ h ∈ Finset.Icc 1 (X - 1),
        if a2 + h = a1 then (f a1 * f a2) * boxShiftedLiouville X h else 0) =
      ∑ h ∈ Finset.Icc 1 (X - 1), (boxShiftedLiouville X h) ^ 2 := by
    rw [Finset.sum_comm]
    have hcomm_prod : (∑ x ∈ Finset.Icc 1 X, ∑ y ∈ Finset.Icc 1 X,
        ∑ h ∈ Finset.Icc 1 (X - 1),
          if x + h = y then (f y * f x) * boxShiftedLiouville X h else 0) =
        ∑ a1 ∈ Finset.Icc 1 X, ∑ a2 ∈ Finset.Icc 1 X,
          ∑ h ∈ Finset.Icc 1 (X - 1),
            if a1 + h = a2 then (f a1 * f a2) * boxShiftedLiouville X h else 0 := by
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
        Finset.sum_congr rfl fun h _ => ?_
      split_ifs <;> ring
    rw [hcomm_prod, hupper]
  rw [hdiag, hupper, hlower]
  ring

/-- By `sum_sq_boxReflectedLiouville_eq_shift_parseval`, shift-averaged decay
$\frac{1}{X^2} \sum_{h=1}^{X-1} |S_X(h)| \to 0$ (cf. [MRT15]) implies mean-square decay
$\frac{1}{X^3} \sum_{N=2}^{2X} R_X(N)^2 \to 0$ of box-truncated reflected correlations whenever
$|\lambda(n)| \le 1$. -/
@[category test, AMS 11]
theorem chowla_liouville_conjecture.test.mean_square_boxReflected_of_shift_average
    (hbnd : ∀ n : ℕ, |(ArithmeticFunction.liouville n : ℝ)| ≤ 1)
    (hshift : Filter.Tendsto
      (fun X : ℕ ↦ (∑ h ∈ Finset.Icc 1 (X - 1), |boxShiftedLiouville X h|) / ((X : ℝ) ^ 2))
      Filter.atTop (nhds 0)) :
    Filter.Tendsto
      (fun X : ℕ ↦
        (∑ N ∈ Finset.Icc 2 (2 * X), (boxReflectedLiouville X N) ^ 2) / ((X : ℝ) ^ 3))
      Filter.atTop (nhds 0) := by
  have hinv : Filter.Tendsto (fun X : ℕ ↦ (1 : ℝ) / (X : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hup : Filter.Tendsto
      (fun X : ℕ ↦ (1 : ℝ) / (X : ℝ) +
        2 * ((∑ h ∈ Finset.Icc 1 (X - 1), |boxShiftedLiouville X h|) / ((X : ℝ) ^ 2)))
      Filter.atTop (nhds 0) := by
    simpa using hinv.add (hshift.const_mul 2)
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ => by positivity) ?_ hup
  filter_upwards [Filter.eventually_gt_atTop 0] with X hX
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
  rw [sum_sq_boxReflectedLiouville_eq_shift_parseval]
  have hf2 : ∑ n ∈ Finset.Icc 1 X, (ArithmeticFunction.liouville n : ℝ) ^ 2 ≤ (X : ℝ) := by
    calc ∑ n ∈ Finset.Icc 1 X, (ArithmeticFunction.liouville n : ℝ) ^ 2
        ≤ ∑ _n ∈ Finset.Icc 1 X, (1 : ℝ) := by
          refine Finset.sum_le_sum fun n _ => ?_
          have habs := hbnd n
          rw [← sq_abs]
          nlinarith [abs_nonneg (ArithmeticFunction.liouville n : ℝ)]
      _ = (X : ℝ) := by simp
  have hf2_nn : 0 ≤ ∑ n ∈ Finset.Icc 1 X, (ArithmeticFunction.liouville n : ℝ) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hdiag_le :
      (∑ n ∈ Finset.Icc 1 X, (ArithmeticFunction.liouville n : ℝ) ^ 2) ^ 2 ≤ (X : ℝ) ^ 2 :=
    pow_le_pow_left₀ hf2_nn hf2 2
  have hshift_le : ∀ h ∈ Finset.Icc 1 (X - 1),
      (boxShiftedLiouville X h) ^ 2 ≤ (X : ℝ) * |boxShiftedLiouville X h| := by
    intro h _
    have habs_S : |boxShiftedLiouville X h| ≤ (X : ℝ) := by
      unfold boxShiftedLiouville
      calc |∑ n ∈ Finset.Icc 1 (X - h),
              (ArithmeticFunction.liouville n : ℝ) * (ArithmeticFunction.liouville (n + h) : ℝ)|
          ≤ ∑ n ∈ Finset.Icc 1 (X - h),
              |(ArithmeticFunction.liouville n : ℝ) *
                (ArithmeticFunction.liouville (n + h) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _n ∈ Finset.Icc 1 (X - h), (1 : ℝ) := by
            refine Finset.sum_le_sum fun n _ => ?_
            rw [abs_mul]
            have h0a := abs_nonneg (ArithmeticFunction.liouville n : ℝ)
            have h0b := abs_nonneg (ArithmeticFunction.liouville (n + h) : ℝ)
            nlinarith [hbnd n, hbnd (n + h)]
        _ = ((X - h : ℕ) : ℝ) := by simp
        _ ≤ (X : ℝ) := by exact_mod_cast Nat.sub_le X h
    rw [← sq_abs, sq]
    exact mul_le_mul_of_nonneg_right habs_S (abs_nonneg _)
  have hsum_shift : ∑ h ∈ Finset.Icc 1 (X - 1), (boxShiftedLiouville X h) ^ 2 ≤
      (X : ℝ) * ∑ h ∈ Finset.Icc 1 (X - 1), |boxShiftedLiouville X h| := by
    calc ∑ h ∈ Finset.Icc 1 (X - 1), (boxShiftedLiouville X h) ^ 2
        ≤ ∑ h ∈ Finset.Icc 1 (X - 1), (X : ℝ) * |boxShiftedLiouville X h| :=
          Finset.sum_le_sum hshift_le
      _ = (X : ℝ) * ∑ h ∈ Finset.Icc 1 (X - 1), |boxShiftedLiouville X h| := by
          rw [← Finset.mul_sum]
  calc ((∑ n ∈ Finset.Icc 1 X, (ArithmeticFunction.liouville n : ℝ) ^ 2) ^ 2 +
          2 * ∑ h ∈ Finset.Icc 1 (X - 1), (boxShiftedLiouville X h) ^ 2) / ((X : ℝ) ^ 3)
      ≤ ((X : ℝ) ^ 2 +
          2 * ((X : ℝ) * ∑ h ∈ Finset.Icc 1 (X - 1), |boxShiftedLiouville X h|)) /
          ((X : ℝ) ^ 3) := by gcongr
    _ = 1 / (X : ℝ) +
          2 * ((∑ h ∈ Finset.Icc 1 (X - 1), |boxShiftedLiouville X h|) / ((X : ℝ) ^ 2)) := by
        field_simp

/-- For any $\pm 1$-valued sequence $f : \mathbb{N} \to \mathbb{Z}$ ($f(n)^2 = 1$ on $[1, 2m-1]$,
such as the Liouville function), the reflected correlation at every even target $2m$ ($m \ge 1$)
satisfies $\sum_{n=1}^{2m-1} f(n) f(2m - n) \equiv 2m - 1 \pmod 4$ and is never zero. -/
@[category textbook, AMS 11]
theorem reflected_unit_sum_even_mod_four_ne_zero (f : ℕ → ℤ) (m : ℕ) (hm : 1 ≤ m)
    (hunit : ∀ n ∈ Finset.Icc 1 (2 * m - 1), f n ^ 2 = 1) :
    (4 : ℤ) ∣ ((∑ n ∈ Finset.Icc 1 (2 * m - 1), f n * f (2 * m - n)) - (2 * (m : ℤ) - 1)) ∧
      (∑ n ∈ Finset.Icc 1 (2 * m - 1), f n * f (2 * m - n)) ≠ 0 := by
  have hsplit : Finset.Icc 1 (2 * m - 1) =
      Finset.Icc 1 (m - 1) ∪ insert m (Finset.Icc (m + 1) (2 * m - 1)) := by
    ext x; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_insert]; omega
  have hdisj : Disjoint (Finset.Icc 1 (m - 1)) (insert m (Finset.Icc (m + 1) (2 * m - 1))) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [Finset.mem_Icc, Finset.mem_insert] at hx1 hx2; omega
  have hmem_m : m ∉ Finset.Icc (m + 1) (2 * m - 1) := by simp only [Finset.mem_Icc]; omega
  have hmirror : (∑ x ∈ Finset.Icc (m + 1) (2 * m - 1), f x * f (2 * m - x)) =
      ∑ n ∈ Finset.Icc 1 (m - 1), f n * f (2 * m - n) := by
    refine Finset.sum_bij (fun x _ => 2 * m - x) ?_ ?_ ?_ ?_
    · intro x hx; simp only [Finset.mem_Icc] at hx ⊢; omega
    · intro a ha b hb hab; simp only [Finset.mem_Icc] at ha hb; omega
    · intro b hb; simp only [Finset.mem_Icc] at hb
      refine ⟨2 * m - b, ?_, by omega⟩
      simp only [Finset.mem_Icc]; omega
    · intro x hx; simp only [Finset.mem_Icc] at hx
      have hsub : 2 * m - (2 * m - x) = x := by omega
      rw [hsub, mul_comm]
  have hm_in : m ∈ Finset.Icc 1 (2 * m - 1) := by simp only [Finset.mem_Icc]; omega
  have hfm : f m * f m = 1 := by
    have hsq := hunit m hm_in
    nlinarith
  have hpair : (∑ n ∈ Finset.Icc 1 (2 * m - 1), f n * f (2 * m - n)) =
      1 + 2 * ∑ n ∈ Finset.Icc 1 (m - 1), f n * f (2 * m - n) := by
    rw [hsplit, Finset.sum_union hdisj, Finset.sum_insert hmem_m, hmirror]
    have hmid : 2 * m - m = m := by omega
    rw [hmid, hfm]
    ring
  have hdvd : (4 : ℤ) ∣ ∑ n ∈ Finset.Icc 1 (m - 1), (2 * (f n * f (2 * m - n)) - 2) := by
    refine Finset.dvd_sum fun n hn => ?_
    have hnI : n ∈ Finset.Icc 1 (2 * m - 1) := by simp only [Finset.mem_Icc] at hn ⊢; omega
    have hpI : 2 * m - n ∈ Finset.Icc 1 (2 * m - 1) := by simp only [Finset.mem_Icc] at hn ⊢; omega
    have hsq : (f n * f (2 * m - n)) ^ 2 = 1 := by
      calc (f n * f (2 * m - n)) ^ 2 = f n ^ 2 * f (2 * m - n) ^ 2 := by ring
        _ = 1 := by rw [hunit n hnI, hunit _ hpI]; ring
    have hfac : (f n * f (2 * m - n) - 1) * (f n * f (2 * m - n) + 1) = 0 := by
      linear_combination hsq
    rcases mul_eq_zero.mp hfac with h1 | h2
    · refine ⟨0, ?_⟩; omega
    · refine ⟨-1, ?_⟩; omega
  have hcard : (Finset.Icc 1 (m - 1)).card = m - 1 := by rw [Nat.card_Icc]; omega
  have hcast : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
  have hrew : (∑ n ∈ Finset.Icc 1 (2 * m - 1), f n * f (2 * m - n)) - (2 * (m : ℤ) - 1) =
      ∑ n ∈ Finset.Icc 1 (m - 1), (2 * (f n * f (2 * m - n)) - 2) := by
    rw [hpair, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, hcard]
    simp only [nsmul_eq_mul, hcast]
    ring
  rw [hrew]
  refine ⟨hdvd, ?_⟩
  intro hzero
  rcases hdvd with ⟨k, hk⟩
  rw [← hrew, hzero] at hk
  omega

end ChowlaLiouvilleConjecture
