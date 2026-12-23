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
# Shapiro's Conjecture on Exponential Polynomials

*References:*
* [Sha58] H. S. Shapiro, *The expansion of mean-periodic functions in series of exponentials*,
  Comm. Pure Appl. Math. **11** (1958), 1–21.
* [Zil02] B. Zilber, *Exponential sums equations and the Schanuel conjecture*,
  J. London Math. Soc. (2) **65** (2002), 27–44.
* [DMT14] P. D'Aquino, A. Macintyre and G. Terzo, *From Schanuel's conjecture to Shapiro's
  conjecture*, Comment. Math. Helv. **89** (2014), 597–627.
  [doi:10.4171/CMH/328](https://doi.org/10.4171/CMH/328)
* [DE26] P. D'Aquino and S. Eterović, *Revisiting the conjectures of Shapiro and Schanuel*,
  [arXiv:2611.11404](https://arxiv.org/abs/2611.11404) (2026).

Let $\mathcal{E}_p(\mathbb{C})$ denote the ring of complex exponential polynomials,
$$\mathcal{E}_p(\mathbb{C}) = \left\{ \sum_{i=1}^n P_i(z) e^{\mu_i z} :
  P_i \in \mathbb{C}[z],\ \mu_i \in \mathbb{C} \right\},$$
and let $\mathcal{E}_s(\mathbb{C}) \subset \mathcal{E}_p(\mathbb{C})$ denote the subring of
complex exponential sums (where the coefficients $P_i$ are constants).

Shapiro (1958) conjectured that if two nonzero exponential polynomials have infinitely many
common zeros in $\mathbb{C}$, then they share a common exponential-polynomial factor with
infinitely many zeros.
D'Aquino, Macintyre and Terzo (2014, Theorem 5.7) proved the exponential-sum case conditionally
on Schanuel's conjecture, and
D'Aquino and Eterović (2026) extended this conditional proof to all exponential polynomials
in $\mathcal{E}_p(\mathbb{C})$. Both forms remain unconditionally open.
-/

@[expose] public section

namespace ShapiroExponentialPolynomials

/-- A function `f : ℂ → ℂ` is a **complex exponential polynomial** if it can be written as a
finite sum `∑ i, (P i).eval z * exp (μ i * z)` with polynomials `P i : Polynomial ℂ` and
frequencies `μ i : ℂ`. -/
def IsExpPoly (f : ℂ → ℂ) : Prop :=
  ∃ (n : ℕ) (P : Fin n → Polynomial ℂ) (μ : Fin n → ℂ),
    ∀ z : ℂ, f z = ∑ i : Fin n, (P i).eval z * Complex.exp (μ i * z)

/-- A function `f : ℂ → ℂ` is a **complex exponential sum** if it can be written as a finite sum
`∑ i, c i * exp (μ i * z)` with constants `c i μ i : ℂ`. -/
def IsExpSum (f : ℂ → ℂ) : Prop :=
  ∃ (n : ℕ) (c μ : Fin n → ℂ),
    ∀ z : ℂ, f z = ∑ i : Fin n, c i * Complex.exp (μ i * z)

/-- Every complex exponential sum is a complex exponential polynomial. -/
@[category API, AMS 11 30]
theorem isExpPoly_of_isExpSum {f : ℂ → ℂ} (hf : IsExpSum f) : IsExpPoly f := by
  rcases hf with ⟨n, c, μ, h⟩
  refine ⟨n, fun i => Polynomial.C (c i), μ, fun z => ?_⟩
  simpa [Polynomial.eval_C] using h z

/-- Every complex polynomial function is an exponential polynomial. -/
@[category test, AMS 11 30]
theorem isExpPoly_polynomial (P : Polynomial ℂ) : IsExpPoly (fun z => P.eval z) := by
  refine ⟨1, fun _ => P, fun _ => 0, fun z => ?_⟩
  simp

/-- The exponential function `z ↦ exp (μ * z)` is an exponential sum. -/
@[category test, AMS 11 30]
theorem isExpSum_exp (μ : ℂ) : IsExpSum (fun z => Complex.exp (μ * z)) := by
  refine ⟨1, fun _ => 1, fun _ => μ, fun z => ?_⟩
  simp

/-- Complex exponential polynomials are closed under addition. -/
@[category API, AMS 11 30]
theorem isExpPoly_add {f g : ℂ → ℂ} (hf : IsExpPoly f) (hg : IsExpPoly g) :
    IsExpPoly (fun z => f z + g z) := by
  rcases hf with ⟨m, P, μ, hf⟩
  rcases hg with ⟨n, Q, ν, hg⟩
  refine ⟨m + n, Fin.append P Q, Fin.append μ ν, fun z => ?_⟩
  dsimp only
  rw [hf z, hg z, Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp [Fin.append_left]
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp [Fin.append_right]

/-- Complex exponential polynomials are closed under multiplication. -/
@[category API, AMS 11 30]
theorem isExpPoly_mul {f g : ℂ → ℂ} (hf : IsExpPoly f) (hg : IsExpPoly g) :
    IsExpPoly (fun z => f z * g z) := by
  rcases hf with ⟨m, P, μ, hf⟩
  rcases hg with ⟨n, Q, ν, hg⟩
  let e : Fin m × Fin n ≃ Fin (m * n) := finProdFinEquiv
  refine ⟨m * n, fun k => P (e.symm k).1 * Q (e.symm k).2,
    fun k => μ (e.symm k).1 + ν (e.symm k).2, fun z => ?_⟩
  dsimp only
  rw [hf z, hg z, Finset.sum_mul_sum]
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv e _ _ fun p => ?_
  simp only [Equiv.symm_apply_apply, Polynomial.eval_mul, add_mul, Complex.exp_add]
  ring

/-- Concrete non-vacuity check: `f(z) = e^z - 1` is a nonzero exponential sum with infinitely
many zeros (`2πik` for `k : ℤ`). -/
@[category test, AMS 11 30]
theorem exp_sub_one_isExpSum_and_infinite_zeros :
    IsExpSum (fun z => Complex.exp z - 1) ∧
      {z : ℂ | Complex.exp z - 1 = 0}.Infinite := by
  constructor
  · refine ⟨2, ![1, -1], ![1, 0], fun z => ?_⟩
    simp [Fin.sum_univ_two, sub_eq_add_neg]
  · refine Set.infinite_of_injective_forall_mem
      (f := fun k : ℤ => (k : ℂ) * (2 * Real.pi * Complex.I)) ?_ ?_
    · intro a b hab
      have hne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      exact Int.cast_injective (mul_right_cancel₀ hne hab)
    · intro k
      simp only [Set.mem_ofPred_eq, sub_eq_zero]
      rw [Complex.exp_eq_one_iff]
      exact ⟨k, rfl⟩

/--
**Shapiro's Conjecture** ([Sha58], p. 18; [DE26], Conjecture 1.1).

If two nonzero complex exponential polynomials `f, g ∈ ℰ_p(ℂ)` have infinitely many common
zeros in `ℂ`, then there exist exponential polynomials `h, q₁, q₂ ∈ ℰ_p(ℂ)` such that
`f = h * q₁`, `g = h * q₂`, and `h` has infinitely many zeros in `ℂ` (in particular, `h`
is a nonzero entire transcendental exponential polynomial vanishing at infinitely many common
zeros of `f` and `g`).
-/
@[category research open, AMS 11 30 32]
theorem shapiro_conjecture (f g : ℂ → ℂ) (hf : IsExpPoly f) (hg : IsExpPoly g)
    (hf0 : f ≠ 0) (hg0 : g ≠ 0)
    (hinf : {z : ℂ | f z = 0 ∧ g z = 0}.Infinite) :
    ∃ h q₁ q₂ : ℂ → ℂ, IsExpPoly h ∧ IsExpPoly q₁ ∧ IsExpPoly q₂ ∧
      (∀ z, f z = h z * q₁ z) ∧ (∀ z, g z = h z * q₂ z) ∧
      {z : ℂ | h z = 0}.Infinite := by
  sorry

/--
**Shapiro's Conjecture for Exponential Sums** ([Sha58]; [DMT14], Theorem 5.7).

If two nonzero complex exponential sums `f, g ∈ ℰ_s(ℂ)` have infinitely many common zeros in
`ℂ`, then they share a common exponential-sum factor `h ∈ ℰ_s(ℂ)` with infinitely many zeros.
-/
@[category research open, AMS 11 30 32]
theorem shapiro_conjecture_exp_sums (f g : ℂ → ℂ) (hf : IsExpSum f) (hg : IsExpSum g)
    (hf0 : f ≠ 0) (hg0 : g ≠ 0)
    (hinf : {z : ℂ | f z = 0 ∧ g z = 0}.Infinite) :
    ∃ h q₁ q₂ : ℂ → ℂ, IsExpSum h ∧ IsExpSum q₁ ∧ IsExpSum q₂ ∧
      (∀ z, f z = h z * q₁ z) ∧ (∀ z, g z = h z * q₂ z) ∧
      {z : ℂ | h z = 0}.Infinite := by
  sorry

end ShapiroExponentialPolynomials
