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
# Erdős Problem 999

*References:*
- [erdosproblems.com/999](https://www.erdosproblems.com/999)
- [Er64b] Erdős, P., _Problems and results on diophantine approximations_. Compositio Math.
  (1964), 52-65.
- [KoMa20] Koukoulopoulos, Dimitris and Maynard, James, _On the Duffin-Schaeffer conjecture_.
  Ann. of Math. (2) (2020), 251--307.
-/

@[expose] public section

open MeasureTheory

namespace Erdos999

/-- `x` is *approximable* with respect to `f` if
$$\left\lvert x-\frac{p}{q}\right\rvert < \frac{f(q)}{q}$$
has infinitely many solutions with $(p,q)=1$. -/
def IsApproximable (f : ℕ → ℝ) (x : ℝ) : Prop :=
  {q : ℕ | 0 < q ∧ ∃ p : ℤ, Int.gcd p q = 1 ∧ |x - p / q| < f q / q}.Infinite

/--
For any function $f:\mathbb{N}\to \mathbb{R}_{\geq 0}$ the property that, for almost all
$\alpha$
$$\left\lvert \alpha-\frac{p}{q}\right\rvert < \frac{f(q)}{q}$$
has infinitely many solutions with $(p,q)=1$, is equivalent to
$$\sum_{q\geq 1}\phi(q)\frac{f(q)}{q}=\infty.$$

The Duffin–Schaeffer conjecture. It is easy to prove that the latter follows from the former.
Erdős proved this in the special case when $f(q)q$ is bounded. The full conjecture was proved by
Koukoulopoulos and Maynard [KoMa20].
-/
@[category research solved, question, AMS 11]
theorem erdos_999 : ∀ f : ℕ → ℝ, (∀ q, 0 ≤ f q) →
    ((∀ᵐ x : ℝ, IsApproximable f x) ↔
      ¬ Summable fun q : ℕ ↦ (Nat.totient q : ℝ) * f q / q) := by
  sorry

/-- It is easy to prove that divergence of the series follows from approximability almost
everywhere (the Borel–Cantelli lemma). -/
@[category textbook, AMS 11]
theorem erdos_999.variants.easy_direction (f : ℕ → ℝ) (hf : ∀ q, 0 ≤ f q)
    (h : ∀ᵐ x : ℝ, IsApproximable f x) :
    ¬ Summable fun q : ℕ ↦ (Nat.totient q : ℝ) * f q / q := by
  intro hsum
  obtain ⟨Q, hQ⟩ := Filter.eventually_atTop.mp
    (hsum.tendsto_atTop_zero.eventually (Iio_mem_nhds one_pos))
  let E : ℕ → Set ℝ := fun q ↦ if Q ≤ q ∧ 0 < q then
    ⋃ a ∈ ({-1, 0, 1} : Finset ℤ), ⋃ r ∈ (Finset.range q).filter q.Coprime,
      Metric.ball ((((r : ℤ) + a * q : ℤ) : ℝ) / q) (f q / q) else ∅
  have hnull : volume (Filter.limsup E Filter.atTop) = 0 := by
    refine measure_limsup_atTop_eq_zero (ne_top_of_le_ne_top (b := ∑' q,
      ENNReal.ofReal (6 * ((Nat.totient q : ℝ) * f q / q))) ?_ (ENNReal.tsum_le_tsum fun q ↦ ?_))
    · rw [← ENNReal.ofReal_tsum_of_nonneg (fun q ↦ by have := hf q; positivity) (hsum.mul_left 6)]
      exact ENNReal.ofReal_ne_top
    · dsimp only [E]; split_ifs with hq
      · refine (measure_biUnion_finset_le _ _).trans
          ((Finset.sum_le_sum fun _ _ ↦ measure_biUnion_finset_le _ _).trans ?_)
        simp only [Real.volume_ball, Finset.sum_const, nsmul_eq_mul,
          show ((Finset.range q).filter q.Coprime).card = Nat.totient q from rfl,
          show ({-1, 0, 1} : Finset ℤ).card = 3 by decide]
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal (by push_cast; ring_nf; rfl)
      · simp
  have hsub : ∀ x ∈ Set.Icc (0 : ℝ) 1, IsApproximable f x → x ∈ Filter.limsup E Filter.atTop := by
    intro x hx hax; rw [Filter.mem_limsup_iff_frequently_mem, Filter.frequently_atTop]; intro N
    obtain ⟨q, ⟨hq, p, hcop, hlt⟩, hNq⟩ := hax.exists_gt (max N Q)
    refine ⟨q, by omega, ?_⟩; dsimp only [E]; rw [if_pos ⟨by omega, hq⟩]
    simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_range, exists_prop]
    have hfq : f q / q < 1 := by
      have : (1 : ℝ) ≤ Nat.totient q := by exact_mod_cast Nat.totient_pos.mpr hq
      have := hQ q (by omega); have := div_nonneg (hf q) (Nat.cast_nonneg q)
      nlinarith [mul_div_assoc (Nat.totient q : ℝ) (f q) (q : ℝ)]
    have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
    have hp1 : -(q : ℤ) < p := by
      have : (-1 : ℝ) * q < p := (lt_div_iff₀ hqR).mp (by linarith [(abs_lt.mp hlt).2, hx.1])
      exact_mod_cast (by push_cast; linarith : (-(q : ℤ) : ℝ) < p)
    have hp2 : p < 2 * (q : ℤ) := by
      have : (p : ℝ) < 2 * q := (div_lt_iff₀ hqR).mp (by linarith [(abs_lt.mp hlt).1, hx.2])
      exact_mod_cast (by push_cast; linarith : (p : ℝ) < ((2 * (q : ℤ) : ℤ) : ℝ))
    have hmod0 : 0 ≤ p % q := Int.emod_nonneg p (by positivity)
    have hmodlt : p % q < q := Int.emod_lt_of_pos p (by positivity)
    have hdiv := Int.emod_add_mul_ediv p q
    refine ⟨p / q, ?_, (p % q).toNat, ⟨by omega, ?_⟩, ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      have : -2 < p / q := (by nlinarith); have : p / q < 2 := (by nlinarith); omega
    · rw [Nat.Coprime, ← Int.gcd_natCast_natCast, Int.toNat_of_nonneg hmod0,
        ← Int.gcd_add_mul_left_right (q : ℤ) (p % q) (p / q), hdiv, Int.gcd_comm]; exact hcop
    · rw [Metric.mem_ball, Real.dist_eq, show (((p % q).toNat : ℤ) + p / q * q) = p by
        rw [Int.toNat_of_nonneg hmod0]; linarith]; exact hlt
  have hae : ∀ᵐ x : ℝ, x ∉ Set.Icc (0 : ℝ) 1 := by
    filter_upwards [h, (by simpa [ae_iff] using hnull : ∀ᵐ x : ℝ, x ∉ Filter.limsup E Filter.atTop)]
      with x hax hnx hx; exact hnx (hsub x hx hax)
  rw [ae_iff] at hae; simp only [not_not, Set.ofPred_mem_eq, Real.volume_Icc] at hae
  norm_num at hae

/-- Erdős [Er64b] proved the conjecture in the special case when $f(q)q$ is bounded. -/
@[category research solved, AMS 11]
theorem erdos_999.variants.erdos (f : ℕ → ℝ) (hf : ∀ q, 0 ≤ f q)
    (hb : ∃ C : ℝ, ∀ q, f q * q ≤ C) :
    (∀ᵐ x : ℝ, IsApproximable f x) ↔
      ¬ Summable fun q : ℕ ↦ (Nat.totient q : ℝ) * f q / q := by
  sorry

end Erdos999
