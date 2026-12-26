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
# Hooley's Hypothesis $R^*$

In §8 (p. 44) of his 1978 paper on the greatest prime factor of values of a cubic polynomial,
Christopher Hooley formulated **Hypothesis $R^*$** on square-root cancellation in incomplete
Kloosterman exponential sums with a linear phase over arbitrary intervals.

For a positive integer modulus $r \ge 1$, integers $l_1, l \in \mathbb{Z}$, and interval
endpoints $\zeta_1, \zeta_2 \in \mathbb{Z}$, define the incomplete Kloosterman sum
$$
  S(l_1, l; r; \zeta_1, \zeta_2)
  = \sum_{\substack{\zeta_1 \le s \le \zeta_2 \\ \gcd(s, r) = 1}}
      e\!\left(\frac{l_1 s + l \bar{s}}{r}\right),
$$
where $e(t) = e^{2\pi i t}$ and $\bar{s}$ denotes the multiplicative inverse of $s$ modulo $r$.

**Hooley's Hypothesis $R^*$** (Hooley 1978, §8, p. 44) asserts that for every $\varepsilon > 0$,
there exists a constant $C = C(\varepsilon) > 0$ such that for all integers $r \ge 1$,
$l_1, l \in \mathbb{Z}$, and $\zeta_1, \zeta_2 \in \mathbb{Z}$ with $0 \le \zeta_2 - \zeta_1 \le r$,
$$
  |S(l_1, l; r; \zeta_1, \zeta_2)|
  \le C \, (\zeta_2 - \zeta_1 + 1)^{1/2} \, r^{\varepsilon} \, \gcd(l, r)^{1/2}.
$$
In particular, when $\gcd(l, r) = 1$, this predicts
$|S(l_1, l; r; \zeta_1, \zeta_2)| \ll_{\varepsilon} (\zeta_2 - \zeta_1 + 1)^{1/2} r^{\varepsilon}$.
While the Weil bound together with the Pólya–Vinogradov completion method gives
$|S(l_1, l; r; \zeta_1, \zeta_2)| \ll_{\varepsilon} r^{1/2 + \varepsilon} \gcd(l, r)^{1/2}$,
achieving square-root cancellation in the interval length $\zeta_2 - \zeta_1 + 1$ uniformly over
$0 \le \zeta_2 - \zeta_1 \le r$ remains open.

*References:*
- C. Hooley, *On the greatest prime factor of a cubic polynomial*, J. Reine Angew. Math.
  **303/304** (1978), 21–50, §8, p. 44.
  [GDZ PDF](https://gdz.sub.uni-goettingen.de/download/pdf/PPN243919689_0303_0304/LOG_0005.pdf)
- É. Fouvry and P. Michel, *Sur certaines sommes d'exponentielles sur les nombres premiers*,
  Ann. Sci. Éc. Norm. Supér. (4) **31** (1998), 93–130.
- J. Bourgain and M. Z. Garaev, *Sumsets of reciprocals in prime fields and multilinear
  Kloosterman sums*, Izv. Math. **78** (2014), 656–707.
-/

@[expose] public section

namespace HooleyHypothesisRStar

/-- The standard analytic number theory additive character $e(t) = e^{2\pi i t}$. -/
noncomputable def e (t : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * t)

/-- The incomplete Kloosterman exponential sum with linear phase
$S(l_1, l; r; \zeta_1, \zeta_2) = \sum_{\zeta_1 \le s \le \zeta_2,\, \gcd(s, r) = 1}
e((l_1 s + l \bar{s}) / r)$, where $\bar{s}$ is the multiplicative inverse of $s$ modulo $r$. -/
noncomputable def incompleteKloostermanSum (l₁ l : ℤ) (r : ℕ) (ζ₁ ζ₂ : ℤ) : ℂ :=
  ∑ s ∈ (Finset.Icc ζ₁ ζ₂).filter (fun s => Nat.Coprime s.natAbs r),
    e (((l₁ : ℝ) * (s : ℝ) + (l : ℝ) * (((s : ZMod r)⁻¹.val : ℕ) : ℝ)) / (r : ℝ))

/-- **Hooley's Hypothesis $R^*$** (Hooley 1978, §8, p. 44).
For every $\varepsilon > 0$, there exists $C > 0$ such that for every positive modulus $r \ge 1$,
every $l_1, l \in \mathbb{Z}$, and every $\zeta_1, \zeta_2 \in \mathbb{Z}$ with
$0 \le \zeta_2 - \zeta_1 \le r$,
$|S(l_1, l; r; \zeta_1, \zeta_2)| \le C \, (\zeta_2 - \zeta_1 + 1)^{1/2} \, r^{\varepsilon}
\, \gcd(|l|, r)^{1/2}$. -/
@[category research open, AMS 11]
theorem hooley_hypothesis_r_star :
    ∀ ε : ℝ, 0 < ε →
      ∃ C : ℝ, 0 < C ∧
        ∀ (r : ℕ) (_ : 1 ≤ r) (l₁ l : ℤ) (ζ₁ ζ₂ : ℤ)
          (_ : 0 ≤ ζ₂ - ζ₁) (_ : ζ₂ - ζ₁ ≤ (r : ℤ)),
          ‖incompleteKloostermanSum l₁ l r ζ₁ ζ₂‖ ≤
            C * ((ζ₂ - ζ₁ + 1 : ℤ) : ℝ) ^ (1 / 2 : ℝ) * (r : ℝ) ^ ε *
              (Nat.gcd l.natAbs r : ℝ) ^ (1 / 2 : ℝ) := by
  sorry

/-- **Hooley's Hypothesis $R^*$ (coprime case).**
When $\gcd(|l|, r) = 1$, Hypothesis $R^*$ simplifies to
$|S(l_1, l; r; \zeta_1, \zeta_2)| \le C \, (\zeta_2 - \zeta_1 + 1)^{1/2} \, r^{\varepsilon}$
for all $0 \le \zeta_2 - \zeta_1 \le r$. -/
@[category research open, AMS 11]
theorem hooley_hypothesis_r_star.variants.coprime :
    ∀ ε : ℝ, 0 < ε →
      ∃ C : ℝ, 0 < C ∧
        ∀ (r : ℕ) (_ : 1 ≤ r) (l₁ l : ℤ) (_ : Nat.Coprime l.natAbs r) (ζ₁ ζ₂ : ℤ)
          (_ : 0 ≤ ζ₂ - ζ₁) (_ : ζ₂ - ζ₁ ≤ (r : ℤ)),
          ‖incompleteKloostermanSum l₁ l r ζ₁ ζ₂‖ ≤
            C * ((ζ₂ - ζ₁ + 1 : ℤ) : ℝ) ^ (1 / 2 : ℝ) * (r : ℝ) ^ ε := by
  sorry

/-- The additive character $e(t) = e^{2\pi i t}$ has unit modulus. -/
@[category test, AMS 11]
theorem norm_e (t : ℝ) : ‖e t‖ = 1 := by
  unfold e
  have h : (2 * Real.pi * Complex.I * (t : ℂ)) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h]
  exact Complex.norm_exp_ofReal_mul_I (2 * Real.pi * t)

/-- The additive character $e(t) = e^{2\pi i t}$ is $1$-periodic. -/
@[category test, AMS 11]
theorem e_add_int (t : ℝ) (k : ℤ) : e (t + k) = e t := by
  unfold e
  have h : (2 * Real.pi * Complex.I * ((t + (k : ℝ) : ℝ) : ℂ)) =
      2 * Real.pi * Complex.I * (t : ℂ) + (k : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- The empty sum over an inverted interval vanishes. -/
@[category test, AMS 11]
theorem incompleteKloostermanSum_empty (l₁ l : ℤ) (r : ℕ) (ζ₁ ζ₂ : ℤ) (h : ζ₂ < ζ₁) :
    incompleteKloostermanSum l₁ l r ζ₁ ζ₂ = 0 := by
  simp [incompleteKloostermanSum, Finset.Icc_eq_empty_of_lt h]

/-- Trivial triangle-inequality bound: $|S(l_1, l; r; \zeta_1, \zeta_2)| \le \zeta_2 - \zeta_1 + 1$
for $\zeta_1 \le \zeta_2$. -/
@[category test, AMS 11]
theorem norm_incompleteKloostermanSum_le (l₁ l : ℤ) (r : ℕ) (ζ₁ ζ₂ : ℤ) (h : ζ₁ ≤ ζ₂) :
    ‖incompleteKloostermanSum l₁ l r ζ₁ ζ₂‖ ≤ ((ζ₂ - ζ₁ + 1 : ℤ) : ℝ) := by
  unfold incompleteKloostermanSum
  calc
    ‖∑ s ∈ (Finset.Icc ζ₁ ζ₂).filter (fun s => Nat.Coprime s.natAbs r),
        e (((l₁ : ℝ) * (s : ℝ) + (l : ℝ) * (((s : ZMod r)⁻¹.val : ℕ) : ℝ)) / (r : ℝ))‖
      ≤ ∑ s ∈ (Finset.Icc ζ₁ ζ₂).filter (fun s => Nat.Coprime s.natAbs r),
          ‖e (((l₁ : ℝ) * (s : ℝ) + (l : ℝ) * (((s : ZMod r)⁻¹.val : ℕ) : ℝ)) / (r : ℝ))‖ :=
            norm_sum_le _ _
    _ = (((Finset.Icc ζ₁ ζ₂).filter (fun s => Nat.Coprime s.natAbs r)).card : ℝ) := by
          simp [norm_e]
    _ ≤ ((Finset.Icc ζ₁ ζ₂).card : ℝ) := by
          exact_mod_cast Finset.card_filter_le _ _
    _ = ((ζ₂ - ζ₁ + 1 : ℤ) : ℝ) := by
          rw [Int.card_Icc]
          have hnn : (0 : ℤ) ≤ ζ₂ + 1 - ζ₁ := by omega
          have hcast : ((ζ₂ + 1 - ζ₁).toNat : ℤ) = ζ₂ - ζ₁ + 1 := by omega
          exact_mod_cast hcast

/-- At $l_1 = l = 0$ and $[\zeta_1, \zeta_2] = [1, r]$ with $r \ge 1$, the complete sum equals
Euler's totient $\varphi(r)$. -/
@[category test, AMS 11]
theorem incompleteKloostermanSum_zero {r : ℕ} (hr : 1 ≤ r) :
    incompleteKloostermanSum 0 0 r 1 r = (Nat.totient r : ℂ) := by
  unfold incompleteKloostermanSum
  simp only [Int.cast_zero, zero_mul, add_zero, zero_div, e, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  norm_cast
  by_cases hr1 : r = 1
  · subst hr1
    decide
  · have hr2 : 2 ≤ r := by omega
    rw [Nat.totient_eq_card_coprime]
    have hbij :
        ((Finset.Icc (1 : ℤ) r).filter (fun s => Nat.Coprime s.natAbs r)).card =
        ((Finset.range r).filter (fun n => Nat.Coprime r n)).card := by
      refine Finset.card_bij (fun s _ => s.toNat) ?_ ?_ ?_
      · intro s hs
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hs ⊢
        obtain ⟨⟨hs1, hsr⟩, hcop⟩ := hs
        have hsn : s.toNat = s.natAbs := by omega
        have hne : s.toNat ≠ r := by
          intro heq
          have : Nat.Coprime r r := by rwa [← hsn, heq] at hcop
          rw [Nat.coprime_self] at this
          omega
        exact ⟨by omega, by rwa [hsn, Nat.coprime_comm]⟩
      · intro s₁ hs₁ s₂ hs₂ h
        simp only [Finset.mem_filter, Finset.mem_Icc] at hs₁ hs₂
        omega
      · intro n hn
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hn ⊢
        obtain ⟨hnr, hcop⟩ := hn
        have hn0 : n ≠ 0 := by
          rintro rfl
          rw [Nat.coprime_zero_right] at hcop
          omega
        refine ⟨(n : ℤ), ⟨⟨by omega, by omega⟩, ?_⟩, by simp⟩
        simpa [Nat.coprime_comm] using hcop
    exact hbij

end HooleyHypothesisRStar
