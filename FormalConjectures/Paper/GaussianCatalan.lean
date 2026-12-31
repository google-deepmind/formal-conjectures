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
# Catalan's equation over the Gaussian integers $\mathbb{Z}[i]$

Brindza, Győry, and Tijdeman [BGT86] proved effective finiteness for non-unit solutions to the
Catalan equation $\alpha^m - \beta^n = 1$ ($m, n \ge 2$, $(m, n) \ne (2, 2)$) over the ring of
integers of any algebraic number field. Over the Gaussian integers $\mathbb{Z}[i]$,
Balasubramanian and Pandey [BP11] classified all nonzero solutions to $\alpha^p - \beta^q = 1$
when at least one of the prime exponents $p, q$ is even (revealing in particular the ramified
degree-$5$ family $(1 \pm 2i)^2 - (1 \mp i)^5 = 1$ alongside $(\pm 3)^2 - 2^3 = 1$ and
$(-2)^3 - (\pm 3i)^2 = 1$), leaving open the odd-odd high-exponent regime $m, n \ge 3$ and the
complete unconditional classification across all $m, n \ge 2$.

*References:*
- [BGT86] B. Brindza, K. Győry, and R. Tijdeman,
  [On the Catalan equation over algebraic number fields](https://doi.org/10.1515/crll.1986.367.90),
  *J. Reine Angew. Math.* **367** (1986), 90–102.
- [BP11] R. Balasubramanian and P. P. Pandey,
  [Catalan's Equation For Even Primes over Quadratic Fields](https://arxiv.org/abs/1112.2688),
  arXiv:1112.2688 (2011).
- [Xi26] W. Xie,
  [The Generalized Signed Catalan Equation over the Gaussian Integers: Complete Classification via
  Arithmetic Tensor Geometry and Lean 4 Formalization](https://doi.org/10.5281/zenodo.25608569),
  [hexagon:2612.07282](https://hexagonmath.org/2612.07282) (`v1.0.1`, 2026).
-/

@[expose] public section

namespace GaussianCatalan

/-- A sign $\varepsilon \in \{1, -1\}$. -/
def IsSign (s : ℤ) : Prop := s = 1 ∨ s = -1

/-- The `8` nonzero Gaussian-integer solutions $(\alpha, \beta)$ to the signed $(2, 3)$ Catalan
equation $\varepsilon \alpha^2 + \delta \beta^3 = 1$ for fixed signs
$\varepsilon, \delta \in \{1, -1\}$. -/
def IsSigned23Sol (ε δ : ℤ) (α β : GaussianInt) : Prop :=
  ((ε = 1 ∧ (α = 3 ∨ α = -3)) ∨
    (ε = -1 ∧ (α = 3 * Zsqrtd.sqrtd ∨ α = -3 * Zsqrtd.sqrtd))) ∧
  β = (-2 * δ : ℤ)

/-- The `12` nonzero Gaussian-integer solutions $(m, n, \alpha, \beta)$ with $m, n \ge 2$ to the
classical Catalan equation $\alpha^m - \beta^n = 1$ in $\mathbb{Z}[i] \setminus \{0\}$
[BP11; Xi26, Corollary 1.3]. -/
def IsClassicalGaussianCatalanSol (m n : ℕ) (α β : GaussianInt) : Prop :=
  (m = 2 ∧ n = 3 ∧ (α = 3 ∨ α = -3) ∧ β = 2) ∨
  (m = 3 ∧ n = 2 ∧ α = -2 ∧ (β = 3 * Zsqrtd.sqrtd ∨ β = -3 * Zsqrtd.sqrtd)) ∨
  (m = 2 ∧ n = 5 ∧
    (((α = ⟨1, 2⟩ ∨ α = ⟨-1, -2⟩) ∧ β = ⟨1, -1⟩) ∨
     ((α = ⟨1, -2⟩ ∨ α = ⟨-1, 2⟩) ∧ β = ⟨1, 1⟩))) ∨
  (m = 5 ∧ n = 2 ∧
    ((α = ⟨-1, 1⟩ ∧ (β = ⟨2, -1⟩ ∨ β = ⟨-2, 1⟩)) ∨
     (α = ⟨-1, -1⟩ ∧ (β = ⟨2, 1⟩ ∨ β = ⟨-2, 1⟩))))

/-- The rational solution $3^2 - 2^3 = 1$ in $\mathbb{Z}[i]$. -/
@[category test, AMS 11]
theorem classical_sol_3_2 : (3 : GaussianInt) ^ 2 - (2 : GaussianInt) ^ 3 = 1 := by
  decide

/-- The imaginary-base solution $(-2)^3 - (3i)^2 = -8 - (-9) = 1$ in $\mathbb{Z}[i]$. -/
@[category test, AMS 11]
theorem classical_sol_neg2_3i :
    (-2 : GaussianInt) ^ 3 - (3 * Zsqrtd.sqrtd : GaussianInt) ^ 2 = 1 := by
  decide

/-- The ramified $(2, 5)$ Gaussian solution $(1 + 2i)^2 - (1 - i)^5 = (-3 + 4i) - (-4 + 4i) = 1$
arising from $2 = -i(1 + i)^2$ [BP11]. -/
@[category test, AMS 11]
theorem classical_sol_ramified_2_5 :
    (⟨1, 2⟩ : GaussianInt) ^ 2 - (⟨1, -1⟩ : GaussianInt) ^ 5 = 1 := by
  decide

/-- **High-exponent signed Catalan conjecture over $\mathbb{Z}[i]$** [BGT86, BP11, Xi26]. For all
exponents $m, n \ge 3$ and signs $\varepsilon, \delta \in \{1, -1\}$, the equation
$\varepsilon \alpha^m + \delta \beta^n = 1$ has no solutions in
$\alpha, \beta \in \mathbb{Z}[i] \setminus \{0\}$ (subsuming in particular the odd-odd exponent
regime left open in [BP11]). -/
@[category research open, AMS 11]
theorem gaussian_catalan_high_exponents (m n : ℕ) (ε δ : ℤ) (α β : GaussianInt)
    (hm : 3 ≤ m) (hn : 3 ≤ n) (hε : IsSign ε) (hδ : IsSign δ) (hα : α ≠ 0) (hβ : β ≠ 0) :
    (ε : GaussianInt) * α ^ m + (δ : GaussianInt) * β ^ n ≠ 1 := by
  sorry

/-- **Complete classical Catalan classification over $\mathbb{Z}[i]$** [BGT86, BP11, Xi26]. Across
all exponents $m, n \ge 2$ and nonzero Gaussian integers $\alpha, \beta \in \mathbb{Z}[i] \setminus \{0\}$,
$\alpha^m - \beta^n = 1$ holds if and only if $(m, n, \alpha, \beta)$ is one of the `12` solutions
in `IsClassicalGaussianCatalanSol`. -/
@[category research open, AMS 11]
theorem gaussian_catalan_classical (m n : ℕ) (α β : GaussianInt)
    (hm : 2 ≤ m) (hn : 2 ≤ n) (hα : α ≠ 0) (hβ : β ≠ 0) :
    α ^ m - β ^ n = 1 ↔ IsClassicalGaussianCatalanSol m n α β := by
  sorry

/-- Every nonzero solution $(\alpha, \beta)$ in $\mathbb{Z}[i]$ to
$\varepsilon \alpha^m + \delta \beta^n = 1$ ($m, n \ge 2$, $\varepsilon, \delta \in \{1, -1\}$)
consists of non-units satisfying $N(\alpha) \ge 2$ and $N(\beta) \ge 2$ [Xi26, Lemma 2.1]
(formalised as `GaussianCatalanChallenge.chal_lemma1_no_unit_or_mixed_solution` in
`PALOMAR-2026-12-24-000233`). -/
@[category research solved, AMS 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-24-000233&version=1"]
theorem gaussian_catalan_classical.variants.no_unit_or_mixed
    (m n : ℕ) (ε δ : ℤ) (α β : GaussianInt) (hm : 2 ≤ m) (hn : 2 ≤ n)
    (hε : IsSign ε) (hδ : IsSign δ) (hα : α ≠ 0) (hβ : β ≠ 0)
    (heq : (ε : GaussianInt) * α ^ m + (δ : GaussianInt) * β ^ n = 1) :
    ¬ IsUnit α ∧ ¬ IsUnit β ∧ 2 ≤ Zsqrtd.norm α ∧ 2 ≤ Zsqrtd.norm β := by
  sorry

/-- For all $k, \ell \ge 1$ and signs $\varepsilon, \delta \in \{1, -1\}$, the even-even signed
Catalan equation $\varepsilon \alpha^{2k} + \delta \beta^{2\ell} = 1$ has no solutions in
$\mathbb{Z}[i] \setminus \{0\}$ [Xi26, Proposition 3.1] (formalised as
`GaussianCatalanChallenge.chal_thm_no_even_even_signed_catalan` in
`PALOMAR-2026-12-24-000233`). -/
@[category research solved, AMS 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-24-000233&version=1"]
theorem gaussian_catalan_classical.variants.even_even
    (k l : ℕ) (ε δ : ℤ) (α β : GaussianInt) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (hε : IsSign ε) (hδ : IsSign δ) (hα : α ≠ 0) (hβ : β ≠ 0) :
    (ε : GaussianInt) * α ^ (2 * k) + (δ : GaussianInt) * β ^ (2 * l) ≠ 1 := by
  sorry

/-- For every $r \ge 1$ and signs $\varepsilon, \delta \in \{1, -1\}$, the equal-odd-exponent
signed Catalan equation $\varepsilon \alpha^{2r + 1} + \delta \beta^{2r + 1} = 1$ has no solutions
in $\mathbb{Z}[i] \setminus \{0\}$ [Xi26, Proposition 3.2] (formalised as
`GaussianCatalanChallenge.chal_thm_no_equal_odd_signed_catalan` in
`PALOMAR-2026-12-24-000233`). -/
@[category research solved, AMS 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-24-000233&version=1"]
theorem gaussian_catalan_high_exponents.variants.equal_odd
    (r : ℕ) (ε δ : ℤ) (α β : GaussianInt) (hr : 1 ≤ r)
    (hε : IsSign ε) (hδ : IsSign δ) (hα : α ≠ 0) (hβ : β ≠ 0) :
    (ε : GaussianInt) * α ^ (2 * r + 1) + (δ : GaussianInt) * β ^ (2 * r + 1) ≠ 1 := by
  sorry

/-- Complete classification of the signed $(2, 3)$ Catalan equation
$\varepsilon \alpha^2 + \delta \beta^3 = 1$ in $\mathbb{Z}[i] \setminus \{0\}$ via rational-chord
projection and fraction-free Euler $2$-isogeny descent [Xi26, Proposition 3.3] (formalised as
`GaussianCatalanChallenge.chal_prop_signed_2_3_gaussian` in `PALOMAR-2026-12-24-000233`). -/
@[category research solved, AMS 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-24-000233&version=1"]
theorem gaussian_catalan_classical.variants.signed_two_three
    (ε δ : ℤ) (α β : GaussianInt) (hε : IsSign ε) (hδ : IsSign δ) (hα : α ≠ 0) (hβ : β ≠ 0) :
    (ε : GaussianInt) * α ^ 2 + (δ : GaussianInt) * β ^ 3 = 1 ↔ IsSigned23Sol ε δ α β := by
  sorry

/-- For every prime $p \ge 5$ and nonzero $\gamma_1, \gamma_2 \in \mathbb{Z}[i] \setminus \{0\}$,
$\gamma_2^p - \gamma_1^p = 2$ holds if and only if $\gamma_1 = -1$ and $\gamma_2 = 1$
[Xi26, Proposition 3.4(1)] (formalised as
`GaussianCatalanChallenge.chal_prop_same_odd_prime_diff_two` in `PALOMAR-2026-12-24-000233`). -/
@[category research solved, AMS 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-24-000233&version=1"]
theorem gaussian_catalan_high_exponents.variants.same_odd_prime_diff_two
    (p : ℕ) (γ₁ γ₂ : GaussianInt) (hp : p.Prime) (h5 : 5 ≤ p) (hγ₁ : γ₁ ≠ 0) (hγ₂ : γ₂ ≠ 0) :
    γ₂ ^ p - γ₁ ^ p = 2 ↔ γ₁ = -1 ∧ γ₂ = 1 := by
  sorry

/-- For every prime $p \ge 5$, signs $\varepsilon, \delta \in \{1, -1\}$, and nonzero
$\alpha, \beta \in \mathbb{Z}[i] \setminus \{0\}$ with $3 \nmid \beta$,
$\varepsilon \alpha^3 + \delta \beta^p \ne 1$ [Xi26, Proposition 3.4(2)] (formalised as
`GaussianCatalanChallenge.chal_prop_no_mixed_3_p_not_dvd3` in `PALOMAR-2026-12-24-000233`). -/
@[category research solved, AMS 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-24-000233&version=1"]
theorem gaussian_catalan_high_exponents.variants.three_and_prime_not_dvd_three
    (p : ℕ) (ε δ : ℤ) (α β : GaussianInt) (hp : p.Prime) (h5 : 5 ≤ p)
    (hε : IsSign ε) (hδ : IsSign δ) (hα : α ≠ 0) (hβ : β ≠ 0)
    (hnot3 : ¬ ((3 : GaussianInt) ∣ β)) :
    (ε : GaussianInt) * α ^ 3 + (δ : GaussianInt) * β ^ p ≠ 1 := by
  sorry

end GaussianCatalan
