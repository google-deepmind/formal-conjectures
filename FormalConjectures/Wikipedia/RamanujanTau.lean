/-
Copyright 2025 The Formal Conjectures Authors.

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
# Ramanujan τ-function

There are two conjectures related to the Ramanujan τ-function:

- Ramanujan-Petersson conjecture: For every prime `p`, the absolute value of the
  Ramanujan τ-function at `p` is bounded by `2 * p^(11/2)`.
- Lehmer's conjecture: The Ramanujan τ-function is never zero for any positive integer `n`.

*References:*
- [Ramanujan-Petersson conjecture](https://en.wikipedia.org/wiki/Ramanujan%E2%80%93Petersson_conjecture)
- [Lehmer's conjecture](https://en.wikipedia.org/wiki/Ramanujan_tau_function#Conjectures_on_the_tau_function)

## Atkin–Serre conjecture

The Atkin–Serre conjecture gives a sharp asymptotic lower bound for the prime Fourier coefficients
of non-CM cuspidal Hecke eigenforms of even weight $k \ge 4$. For the Ramanujan $\Delta$-function
(weight $k = 12$, whose Fourier coefficients are the Ramanujan $\tau$-function `RamanujanTau.τ`),
it states that for every $\varepsilon > 0$,
$$|\tau(p)| \gg_\varepsilon p^{9/2 - \varepsilon}$$
for all sufficiently large primes $p$.

Together with Deligne's theorem ($|\tau(p)| \le 2 p^{11/2}$), this predicts that $|\tau(p)|$
cannot be unusually small at primes; in particular, it implies that $\tau(p) \ne 0$ for all
sufficiently large primes $p$ (an asymptotic prime case of Lehmer's conjecture).

*References:*
- J.-P. Serre, *Divisibilité de certaines fonctions arithmétiques*, Enseign. Math. (2) **22**
  (1976), 227–260.
- A. Gafni, J. Thorner, and P.-J. Wong, *Almost all primes satisfy the Atkin–Serre conjecture
  and are not extremal*, Res. Number Theory **7** (2021), Paper No. 31,
  [arXiv:2003.09026](https://arxiv.org/abs/2003.09026).

## Prime values

It is conjectured that $|\tau(n)|$ takes infinitely many prime values for positive integers $n$.
The smallest such prime value is $|\tau(251^2)| = 80561663527802406257321747$.

*Reference:*
- [BGPS22] M. A. Bennett, A. Gherga, V. Patel, and S. Siksek, *Odd values of the Ramanujan tau
  function*, Math. Ann. **382** (2022), 203–238,
  [doi:10.1007/s00208-021-02241-3](https://doi.org/10.1007/s00208-021-02241-3).
  See [arXiv:2101.02933, §1, p. 3](https://arxiv.org/pdf/2101.02933v1#page=3).

## Non-ordinary primes

A prime $p$ is *non-ordinary* for the Ramanujan $\tau$-function if $p$ divides $\tau(p)$.
The non-ordinary primes below $10^{10}$ are $2, 3, 5, 7, 2411$ and $7758337633$
([LY10, abstract], [WYZ26, §1]). It is an open question whether there are infinitely many
non-ordinary primes ([LY10, §1, p. 2], [WYZ26, Remark 4.2]).
Bennett, Gherga, Patel, and Siksek expect that there are infinitely many
([BGPS22, arXiv:2101.02933, §3, p. 7](https://arxiv.org/pdf/2101.02933v1#page=7)).
In contrast, the ordinary primes, for which $p$ does not divide $\tau(p)$, are known to be
infinite in number [WYZ26, Theorem 1.1].

*References:*
- [LY10] N. Lygeros and O. Rozier, *A new solution to the equation
  $\tau(p) \equiv 0 \pmod{p}$*, J. Integer Seq. **13** (2010), Article 10.7.4,
  [§1, p. 2](https://cs.uwaterloo.ca/journals/JIS/VOL13/Lygeros/lygeros5.pdf#page=2).
- [WYZ26] H. Wang, S. Yi, and B. Zhang, *A positive proportion of primes are ordinary for
  Ramanujan's discriminant*,
  [arXiv:2612.16169](https://arxiv.org/abs/2612.16169), 2026.
-/

@[expose] public section

namespace RamanujanTau

open PowerSeries PowerSeries.WithPiTopology

noncomputable def Δ : PowerSeries ℤ := X * ∏' (n : ℕ+), (1 - X ^ (n : ℕ)) ^ 24

noncomputable def τ (n : ℕ) : ℤ := PowerSeries.coeff n Δ


@[category API, AMS 11]
lemma multipliable : Multipliable fun n : ℕ+ ↦ ((1 - X ^ (n : ℕ)) ^ 24 : PowerSeries ℤ) :=
  multipliable_pnat_iff_multipliable_succ (f := fun n : ℕ ↦ ((1 - X ^ n) ^ 24 : PowerSeries ℤ))
    |>.mpr ((multipliable_one_sub_X_pow ℤ).pow 24)

@[category test, AMS 11]
lemma τ_zero : τ 0 = 0 := by simp [τ, Δ]

@[category test, AMS 11]
lemma τ_one : τ 1 = 1 := by
  obtain ⟨i, hi⟩ := by simpa using ((continuous_constantCoeff ℤ).tendsto _).comp multipliable.hasProd
  simp [τ, Δ, hi i]

@[category test, AMS 11]
lemma τ_two : τ 2 = -24 := by
  -- Only the `n = 1` factor contributes to the `X`-coefficient of the product; eventual
  -- constancy of the convergent product transfers this to `Δ`.
  have key : ∀ s : Finset ℕ+,
      coeff 1 (∏ n ∈ s, ((1 - X ^ (n : ℕ)) ^ 24 : PowerSeries ℤ)) =
        if 1 ∈ s then -24 else 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, coeff_one_mul, ih, coeff_one_pow]
      rcases eq_or_ne a 1 with rfl | h
      · simp [ha, coeff_one]
      · have h' : (a : ℕ) ≠ 1 := by simpa using h
        simp [coeff_one, coeff_X_pow, h.symm, h'.symm]
  obtain ⟨i, hi⟩ := by
    simpa using ((continuous_coeff ℤ 1).tendsto _).comp multipliable.hasProd
  have h2 := hi (insert 1 i) (Finset.subset_insert _ _)
  rw [key] at h2
  simp only [Finset.mem_insert_self, ite_eq_left] at h2
  simp [τ, Δ, show (2 : ℕ) = 1 + 1 from rfl, coeff_succ_X_mul, ← h2]


/-- The Ramanujan-Petersson conjecture: $|\tau(p)| \le 2 p^{11/2}$ for primes $p$. -/
@[category research solved, AMS 11]
theorem ramanujan_petersson : ∀ p : ℕ, Prime p → abs (τ p) ≤ 2 * (p : ℝ) ^ ((11 : ℝ) / 2) := by
  sorry

/-- Lehmer's conjecture: $\tau(n) \ne 0$ for all $n > 0$. -/
@[category research open, AMS 11]
theorem lehmer_ramanujan_tau : ∀ n > 0, τ n ≠ 0 := by
  sorry

/-- It is conjectured that there are infinitely many primes $\ell$ such that
$\ell = |\tau(n)|$ for some positive integer $n$ ([BGPS22], arXiv:2101.02933, §1, p. 3). -/
@[category research open, AMS 11]
theorem infinite_prime_values :
    {ℓ : ℕ | ℓ.Prime ∧ ∃ n : ℕ, 0 < n ∧ (τ n).natAbs = ℓ}.Infinite := by
  sorry

/-- Are there infinitely many non-ordinary primes, that is, primes $p$ such that $p$ divides
$\tau(p)$ ([LY10, §1, p. 2]; [WYZ26, Remark 4.2])? -/
@[category research open, question, AMS 11]
theorem infinite_nonordinary_primes : {p : ℕ | p.Prime ∧ (p : ℤ) ∣ τ p}.Infinite := by
  sorry

/-- The prime $2$ is non-ordinary, since $\tau(2) = -24$. -/
@[category test, AMS 11]
theorem two_dvd_tau_two : (2 : ℤ) ∣ τ 2 := by
  rw [τ_two]
  norm_num

namespace AtkinSerreConjecture

open Filter

/--
The Atkin–Serre conjecture for the Ramanujan $\tau$-function: for every $\varepsilon > 0$,
there exists a constant $C > 0$ such that $|\tau(p)| \ge C \cdot p^{9/2 - \varepsilon}$ for all
sufficiently large primes $p$.
-/
@[category research open, AMS 11]
theorem atkin_serre_conjecture :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ᶠ p : ℕ in atTop, p.Prime → C * (p : ℝ) ^ ((9 : ℝ) / 2 - ε) ≤ |(τ p : ℝ)| := by
  sorry

/--
The Atkin–Serre conjecture is equivalent to its constant-free asymptotic formulation:
for every $\varepsilon > 0$, $|\tau(p)| \ge p^{9/2 - \varepsilon}$ for all sufficiently large
primes $p$.
-/
@[category API, AMS 11]
theorem atkin_serre_iff_const_free :
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ᶠ p : ℕ in atTop, p.Prime → C * (p : ℝ) ^ ((9 : ℝ) / 2 - ε) ≤ |(τ p : ℝ)|) ↔
    (∀ ε : ℝ, 0 < ε →
      ∀ᶠ p : ℕ in atTop, p.Prime → (p : ℝ) ^ ((9 : ℝ) / 2 - ε) ≤ |(τ p : ℝ)|) := by
  constructor
  · intro h ε hε
    obtain ⟨C, hC, hbound⟩ := h (ε / 2) (by linarith)
    have htend : Tendsto (fun p : ℕ => (p : ℝ) ^ (ε / 2)) atTop atTop :=
      (tendsto_rpow_atTop (by linarith : (0 : ℝ) < ε / 2)).comp tendsto_natCast_atTop_atTop
    have hlarge : ∀ᶠ p : ℕ in atTop, C⁻¹ ≤ (p : ℝ) ^ (ε / 2) :=
      htend.eventually (eventually_ge_atTop C⁻¹)
    filter_upwards [hbound, hlarge, eventually_gt_atTop 0] with p hp hC' hp0 hprime
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp0
    have h1 : (1 : ℝ) ≤ C * (p : ℝ) ^ (ε / 2) := by
      have := mul_le_mul_of_nonneg_left hC' hC.le
      rwa [mul_inv_cancel₀ hC.ne'] at this
    calc
      (p : ℝ) ^ ((9 : ℝ) / 2 - ε)
          = (p : ℝ) ^ ((9 : ℝ) / 2 - ε) * 1 := (mul_one _).symm
      _ ≤ (p : ℝ) ^ ((9 : ℝ) / 2 - ε) * (C * (p : ℝ) ^ (ε / 2)) :=
          mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hp_pos.le _)
      _ = C * ((p : ℝ) ^ ((9 : ℝ) / 2 - ε) * (p : ℝ) ^ (ε / 2)) := by ring
      _ = C * (p : ℝ) ^ ((9 : ℝ) / 2 - ε / 2) := by
          rw [← Real.rpow_add hp_pos]
          congr 2
          ring
      _ ≤ |(τ p : ℝ)| := hp hprime
  · intro h ε hε
    refine ⟨1, one_pos, ?_⟩
    filter_upwards [h ε hε] with p hp hprime
    simpa using hp hprime

/--
The Atkin–Serre bound implies that $\tau(p) \ne 0$ for all sufficiently large primes $p$.
-/
@[category test, AMS 11]
theorem atkin_serre_implies_eventually_tau_ne_zero
    (h : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ᶠ p : ℕ in atTop, p.Prime → C * (p : ℝ) ^ ((9 : ℝ) / 2 - ε) ≤ |(τ p : ℝ)|) :
    ∀ᶠ p : ℕ in atTop, p.Prime → τ p ≠ 0 := by
  obtain ⟨C, hC, hbound⟩ := h 1 one_pos
  filter_upwards [hbound, eventually_gt_atTop 0] with p hp hp0 hprime hzero
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp0
  have hpos : 0 < C * (p : ℝ) ^ ((9 : ℝ) / 2 - 1) :=
    mul_pos hC (Real.rpow_pos_of_pos hp_pos _)
  have hle := hp hprime
  rw [hzero] at hle
  simp at hle
  linarith

/--
The Atkin–Serre bound implies that $|\tau(p)|$ is unbounded over primes $p$.
-/
@[category test, AMS 11]
theorem atkin_serre_implies_unbounded
    (h : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ᶠ p : ℕ in atTop, p.Prime → C * (p : ℝ) ^ ((9 : ℝ) / 2 - ε) ≤ |(τ p : ℝ)|) :
    ∀ M : ℝ, ∃ p : ℕ, p.Prime ∧ M ≤ |(τ p : ℝ)| := by
  have hcf := (atkin_serre_iff_const_free.mp h) (7 / 2) (by norm_num)
  rw [eventually_atTop] at hcf
  obtain ⟨N, hN⟩ := hcf
  intro M
  obtain ⟨p, hpge, hprime⟩ := Nat.exists_infinite_primes (max N (Nat.ceil (max M 0)))
  refine ⟨p, hprime, ?_⟩
  have h1 : (p : ℝ) ^ ((9 : ℝ) / 2 - 7 / 2) ≤ |(τ p : ℝ)| :=
    hN p (le_trans (le_max_left _ _) hpge) hprime
  have hexp : (9 : ℝ) / 2 - 7 / 2 = 1 := by norm_num
  rw [hexp, Real.rpow_one] at h1
  have h2 : max M 0 ≤ (p : ℝ) := by
    exact le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_trans (le_max_right _ _) hpge))
  linarith [le_max_left M 0]

/--
At the first prime $p = 2$, $|\tau(2)| = 24$ already exceeds $2^{9/2} \approx 22.63$.
-/
@[category test, AMS 11]
theorem abs_tau_two_ge_rpow : (2 : ℝ) ^ ((9 : ℝ) / 2) ≤ |(τ 2 : ℝ)| := by
  rw [τ_two]
  norm_num
  have hsq : ((2 : ℝ) ^ ((9 : ℝ) / 2)) ^ 2 ≤ (24 : ℝ) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) ((9 : ℝ) / 2)]

end AtkinSerreConjecture

end RamanujanTau
