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
# The Linnik–Selberg Conjecture on Sums of Kloosterman Sums

For integers $m, n \in \mathbb{Z}$ and a positive integer $c \ge 1$, the classical **Kloosterman sum**
is defined by
$$S(m, n; c) = \sum_{\substack{a \bmod c \\ (a, c) = 1}} e\!\left(\frac{ma + n\bar{a}}{c}\right),$$
where $e(z) = e^{2\pi i z}$ and $a\bar{a} \equiv 1 \pmod c$.

Weil's bound gives $|S(m, n; c)| \le \tau(c) \gcd(m, n, c)^{1/2} c^{1/2}$ for each individual
modulus $c$, which yields $\sum_{c \le X} S(m, n; c) / c \ll_{m,n,\varepsilon} X^{1/2 + \varepsilon}$.
**Linnik's conjecture** [Li62] and **Selberg's conjecture** [Se65] predict square-root cancellation
in the sign changes of $S(m, n; c)$ as $c$ varies.

As explained in [ST09, equations (3), (6), and (7)], the original uniform estimate
$\sum_{c \le X} S(m, n; c) / c \ll_\varepsilon X^\varepsilon$ with an implied constant independent
of $m, n$ is false (equation (6) in [ST09]). Sarnak and Tsimerman therefore formulate the modified
uniform **Linnik–Selberg conjecture** ([ST09, equation (7)]): for every $\varepsilon > 0$, there
exists a constant $A = A(\varepsilon) > 0$ depending only on $\varepsilon$ such that for all
nonzero integers $m, n$ and all $X \ge 1$,
$$\left|\sum_{1 \le c \le X} \frac{S(m, n; c)}{c}\right| \le A \cdot (|mn| X)^{\varepsilon},$$
with the corresponding unweighted variant
$\left|\sum_{1 \le c \le X} S(m, n; c)\right| \le A \cdot X (|mn| X)^{\varepsilon}$.
Allowing $A$ to depend on $m$ and $n$ gives the weaker fixed-parameter consequence
$`linnik_selberg_kloosterman_conjecture.variants.fixed_parameters`.

Using his trace formula, Kuznetsov [Ku80] proved the first nontrivial bound
$\sum_{c \le X} S(m, n; c) / c \ll_{m, n} X^{1/6} (\log 2X)^{1/3}$, and Sarnak and Tsimerman [ST09]
made the dependence on $m, n$ explicit. The full conjecture remains open.

*References:*
- [Li62] Yu. V. Linnik, *Additive problems and eigenvalues of the modular operators*,
  Proc. Internat. Congr. Mathematicians (Stockholm, 1962), Inst. Mittag-Leffler, Djursholm (1963),
  270–284.
- [Se65] A. Selberg, *On the estimation of Fourier coefficients of modular forms*,
  Proc. Sympos. Pure Math., Vol. VIII, Amer. Math. Soc., Providence, R.I. (1965), 1–15.
- [Ku80] N. V. Kuznetsov, *Petersson's conjecture for cusp forms of weight zero and Linnik's
  conjecture. Sums of Kloosterman sums*, Mat. Sb. (N.S.) 111(153) (1980), 334–383
  (English transl. Math. USSR-Sb. 39 (1981), 299–342).
- [ST09] P. Sarnak and J. Tsimerman,
  [*On Linnik and Selberg's conjecture about sums of Kloosterman sums*](https://web.math.princeton.edu/sarnak/LinnikSelbergApr07.pdf),
  in *Algebra, Arithmetic, and Geometry: In Honor of Yu. I. Manin*, Vol. II, Progr. Math.
  270, Birkhäuser (2009), 619–635.
-/

@[expose] public section

open Complex Finset

namespace LinnikSelbergKloosterman

/-- The classical Kloosterman sum $S(m, n; c) = \sum_{a \in (\mathbb{Z}/c\mathbb{Z})^\times}
e^{2\pi i (m a + n a^{-1}) / c}$ for $c \ge 1$, and $0$ for $c = 0$. -/
noncomputable def kloostermanSum (m n : ℤ) (c : ℕ) : ℂ :=
  if hc : c = 0 then 0
  else
    letI : NeZero c := ⟨hc⟩
    ∑ a : (ZMod c)ˣ,
      Complex.exp (2 * Real.pi * Complex.I *
        (((m * ((a : ZMod c).val : ℤ) + n * (((a⁻¹ : (ZMod c)ˣ) : ZMod c).val : ℤ) : ℤ) : ℂ) /
          (c : ℂ)))

/--
**The uniform Linnik–Selberg conjecture** ([ST09, equation (7)]): for every $\varepsilon > 0$,
there exists a constant $A > 0$ depending only on $\varepsilon$ such that for all nonzero
integers $m, n$ and all $X \ge 1$,
$$\left|\sum_{1 \le c \le X} \frac{S(m, n; c)}{c}\right| \le A \cdot (|mn| X)^{\varepsilon}.$$
-/
@[category research open, AMS 11]
theorem linnik_selberg_kloosterman_conjecture (ε : ℝ) (hε : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∀ (m n : ℤ), m ≠ 0 → n ≠ 0 → ∀ X : ℕ, 1 ≤ X →
      ‖∑ c ∈ Finset.Icc 1 X, kloostermanSum m n c / (c : ℂ)‖ ≤
        A * ((|(m * n : ℤ)| : ℝ) * (X : ℝ)) ^ ε := by
  sorry

/--
Unweighted form of the uniform **Linnik–Selberg conjecture** ([ST09, equation (7)]): for every
$\varepsilon > 0$, there exists a constant $A > 0$ depending only on $\varepsilon$ such that for
all nonzero integers $m, n$ and all $X \ge 1$,
$$\left|\sum_{1 \le c \le X} S(m, n; c)\right| \le A \cdot X \cdot (|mn| X)^{\varepsilon}.$$
-/
@[category research open, AMS 11]
theorem linnik_selberg_kloosterman_conjecture.variants.unweighted (ε : ℝ) (hε : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∀ (m n : ℤ), m ≠ 0 → n ≠ 0 → ∀ X : ℕ, 1 ≤ X →
      ‖∑ c ∈ Finset.Icc 1 X, kloostermanSum m n c‖ ≤
        A * (X : ℝ) * ((|(m * n : ℤ)| : ℝ) * (X : ℝ)) ^ ε := by
  sorry

/--
Weaker fixed-parameter form of the **Linnik–Selberg conjecture** (allowing $A$ to depend on $m$
and $n$): for any nonzero integers $m, n$ and every $\varepsilon > 0$, there exists a constant
$A > 0$ such that for all $X \ge 1$,
$$\left|\sum_{1 \le c \le X} \frac{S(m, n; c)}{c}\right| \le A \cdot X^{\varepsilon}.$$
-/
@[category research open, AMS 11]
theorem linnik_selberg_kloosterman_conjecture.variants.fixed_parameters (m n : ℤ)
    (hm : m ≠ 0) (hn : n ≠ 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∀ X : ℕ, 1 ≤ X →
      ‖∑ c ∈ Finset.Icc 1 X, kloostermanSum m n c / (c : ℂ)‖ ≤ A * (X : ℝ) ^ ε := by
  sorry

/-- For $c = 1$, $S(m, n; 1) = 1$ for all $m, n \in \mathbb{Z}$. -/
@[category test, AMS 11]
theorem kloostermanSum_one (m n : ℤ) : kloostermanSum m n 1 = 1 := by
  simp [kloostermanSum, Subsingleton.elim ((default : (ZMod 1)ˣ) : ZMod 1) 0,
    Subsingleton.elim (((default : (ZMod 1)ˣ)⁻¹ : (ZMod 1)ˣ) : ZMod 1) 0]

/-- Symmetry of Kloosterman sums: $S(m, n; c) = S(n, m; c)$ for all $m, n \in \mathbb{Z}$ and
$c \in \mathbb{N}$. -/
@[category test, AMS 11]
theorem kloostermanSum_comm (m n : ℤ) (c : ℕ) :
    kloostermanSum m n c = kloostermanSum n m c := by
  unfold kloostermanSum
  split_ifs with hc
  · rfl
  · let : NeZero c := ⟨hc⟩
    refine Fintype.sum_equiv (Equiv.inv (ZMod c)ˣ) _ _ (fun a => ?_)
    simp only [Equiv.inv_apply, inv_inv]
    ring_nf

/-- When $m = n = 0$, $S(0, 0; c) = \varphi(c)$ for all $c \ge 1$ (showing that the hypotheses
$m \ne 0, n \ne 0$ in the Linnik–Selberg conjecture are essential). -/
@[category test, AMS 11]
theorem kloostermanSum_zero_zero (c : ℕ) (hc : c ≠ 0) :
    kloostermanSum 0 0 c = (Nat.totient c : ℂ) := by
  unfold kloostermanSum
  simp only [hc, ↓reduceDIte]
  let : NeZero c := ⟨hc⟩
  simp [ZMod.card_units_eq_totient]

/-- Trivial bound: $|S(m, n; c)| \le \varphi(c)$ for all $m, n \in \mathbb{Z}$ and $c \ge 1$. -/
@[category test, AMS 11]
theorem norm_kloostermanSum_le_totient (m n : ℤ) (c : ℕ) (hc : c ≠ 0) :
    ‖kloostermanSum m n c‖ ≤ (Nat.totient c : ℝ) := by
  unfold kloostermanSum
  simp only [hc, ↓reduceDIte]
  let : NeZero c := ⟨hc⟩
  calc
    ‖∑ a : (ZMod c)ˣ, Complex.exp (2 * Real.pi * Complex.I *
        (((m * ((a : ZMod c).val : ℤ) + n * (((a⁻¹ : (ZMod c)ˣ) : ZMod c).val : ℤ) : ℤ) : ℂ) /
          (c : ℂ)))‖
      ≤ ∑ a : (ZMod c)ˣ, ‖Complex.exp (2 * Real.pi * Complex.I *
        (((m * ((a : ZMod c).val : ℤ) + n * (((a⁻¹ : (ZMod c)ˣ) : ZMod c).val : ℤ) : ℤ) : ℂ) /
          (c : ℂ)))‖ := norm_sum_le _ _
    _ = ∑ _a : (ZMod c)ˣ, (1 : ℝ) := by
        refine Finset.sum_congr rfl (fun a _ => ?_)
        have h : 2 * Real.pi * Complex.I *
            (((m * ((a : ZMod c).val : ℤ) + n * (((a⁻¹ : (ZMod c)ˣ) : ZMod c).val : ℤ) : ℤ) : ℂ) /
              (c : ℂ)) =
            (((2 * Real.pi * ((m * ((a : ZMod c).val : ℤ) +
              n * (((a⁻¹ : (ZMod c)ˣ) : ZMod c).val : ℤ) : ℤ) : ℝ) / (c : ℝ)) : ℝ) : ℂ) *
              Complex.I := by
          push_cast
          ring
        rw [h, Complex.norm_exp_ofReal_mul_I]
    _ = (Nat.totient c : ℝ) := by
        simp [ZMod.card_units_eq_totient]

@[category API, AMS 11]
private lemma exp_two_pi_I_div_eq_of_zmod_eq {c : ℕ} (hc : c ≠ 0) {k₁ k₂ : ℤ}
    (h : (k₁ : ZMod c) = (k₂ : ZMod c)) :
    Complex.exp (2 * Real.pi * Complex.I * ((k₁ : ℂ) / (c : ℂ))) =
      Complex.exp (2 * Real.pi * Complex.I * ((k₂ : ℂ) / (c : ℂ))) := by
  have hdvd : (c : ℤ) ∣ k₁ - k₂ := by
    have hsub : ((k₁ - k₂ : ℤ) : ZMod c) = 0 := by simp [h]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (k₁ - k₂) c).mp hsub
  obtain ⟨q, hq⟩ := hdvd
  have hk₁ : (k₁ : ℂ) = (k₂ : ℂ) + (c : ℂ) * (q : ℂ) := by
    have h1 : k₁ = k₂ + c * q := by linarith
    exact_mod_cast h1
  have hcC : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hc
  have harg : 2 * Real.pi * Complex.I * ((k₁ : ℂ) / (c : ℂ)) =
      2 * Real.pi * Complex.I * ((k₂ : ℂ) / (c : ℂ)) + (q : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [hk₁]
    field_simp [hcC]
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Every Kloosterman sum $S(m, n; c)$ is real-valued: $\overline{S(m, n; c)} = S(m, n; c)$. -/
@[category test, AMS 11]
theorem kloostermanSum_conj (m n : ℤ) (c : ℕ) :
    starRingEnd ℂ (kloostermanSum m n c) = kloostermanSum m n c := by
  unfold kloostermanSum
  split_ifs with hc
  · simp
  · let : NeZero c := ⟨hc⟩
    rw [map_sum]
    refine Fintype.sum_equiv (Equiv.neg (ZMod c)ˣ) _ _ (fun a => ?_)
    rw [← Complex.exp_conj]
    have hconj : starRingEnd ℂ (2 * Real.pi * Complex.I *
        (((m * ((a : ZMod c).val : ℤ) + n * (((a⁻¹ : (ZMod c)ˣ) : ZMod c).val : ℤ) : ℤ) : ℂ) /
          (c : ℂ))) =
        2 * Real.pi * Complex.I *
        (((-(m * ((a : ZMod c).val : ℤ) + n * (((a⁻¹ : (ZMod c)ˣ) : ZMod c).val : ℤ)) : ℤ) : ℂ) /
          (c : ℂ)) := by
      simp only [map_mul, map_div₀, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_intCast,
        map_natCast]
      push_cast
      ring
    rw [hconj]
    apply exp_two_pi_I_div_eq_of_zmod_eq hc
    simp only [Equiv.neg_apply, Int.cast_neg, Int.cast_add, Int.cast_mul, Int.cast_natCast,
      ZMod.natCast_zmod_val, Units.val_neg, inv_neg]
    ring

end LinnikSelbergKloosterman
