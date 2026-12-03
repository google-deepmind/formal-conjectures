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
# Mathoverflow 263092

Let $P \in \mathbb{C}[z_1, \dots, z_n]$ be a complex polynomial in $n$ variables with real zero
set $Z = \{x \in \mathbb{R}^n : P(x) = 0\}$, and define $H : \mathbb{R}^n \to \mathbb{C}$ by
$H(x) = 1 / P(x)$ for $x \in \mathbb{R}^n \setminus Z$ and $H(x) = 0$ for $x \in Z$. If
$H \in L^1_{\mathrm{loc}}(\mathbb{R}^n)$, does the distribution
$T(\varphi) = \int_{\mathbb{R}^n} H(x) \varphi(x) \, dx$ extend from compactly supported smooth
test functions to a continuous $\mathbb{C}$-linear functional on the Schwartz space
$\mathcal{S}(\mathbb{R}^n, \mathbb{C})$?

The question was posed on February 25, 2017 (following the asker's earlier January 20, 2017 post
[math.stackexchange/2106303](https://math.stackexchange.com/questions/2106303)) and edited on
April 13, 2017 to record examples with nonempty $Z$ and Hörmander's polynomial-distance inequality
(*Ark. Mat.* 3, 1958), which handles the case $Z = \emptyset$; comments by the asker, Liviu
Nicolaescu, and Vinícius Novelli further distinguished extending $T$ from non-unique tempered
division solutions to $P S = 1$ (Atiyah, *Comm. Pure Appl. Math.* 23, 1970). The answer is **yes**
unconditionally for all $n \ge 0$ and all $P \in \mathbb{C}[z_1, \dots, z_n]$: more generally, for
every real $\beta > 0$, local integrability of $\|P(x)\|^{-\beta}$ on $\mathbb{R}^n$ implies global
integrability of $\|P(x)\|^{-\beta} (1 + \|x\|^2)^{-M}$ for some $M \in \mathbb{N}$ (via the global
Bernstein–Sato functional equation, *Funct. Anal. Appl.* 6, 1972), so $H \varphi$ is globally
integrable and $L(\varphi) = \int_{\mathbb{R}^n} H(x) \varphi(x) \, dx$ defines a continuous linear
functional across all of $\mathcal{S}(\mathbb{R}^n, \mathbb{C})$.

*Reference:* [mathoverflow/263092](https://mathoverflow.net/questions/263092) asked by
[*Maurizio Barbato*](https://mathoverflow.net/users/99197/maurizio-barbato)
-/

@[expose] public section

namespace Mathoverflow263092

open MeasureTheory
open scoped BigOperators

/-- Evaluation of a complex polynomial `P : MvPolynomial (Fin n) ℂ` at a real point `x ∈ ℝⁿ`. -/
noncomputable def evalComplexPoly (n : ℕ) (P : MvPolynomial (Fin n) ℂ)
    (x : EuclideanSpace ℝ (Fin n)) : ℂ :=
  MvPolynomial.eval (fun i => ((x i : ℝ) : ℂ)) P

/-- The truncated reciprocal `H : ℝⁿ → ℂ` of a complex polynomial `P`: `(P(x))⁻¹` off the real
zero set and `0` on the real zero set. -/
noncomputable def recipPoly (n : ℕ) (P : MvPolynomial (Fin n) ℂ)
    (x : EuclideanSpace ℝ (Fin n)) : ℂ :=
  if MvPolynomial.eval (fun i => ((x i : ℝ) : ℂ)) P = 0 then 0
  else (MvPolynomial.eval (fun i => ((x i : ℝ) : ℂ)) P)⁻¹

/-- Iterated coordinate partial derivative `∂^β u` on `ℝⁿ` for a multi-index `β : Fin n → ℕ`. -/
noncomputable def multiPartial {n : ℕ} (β : Fin n → ℕ)
    (u : EuclideanSpace ℝ (Fin n) → ℂ) : EuclideanSpace ℝ (Fin n) → ℂ :=
  ((List.finRange n).flatMap fun i => List.replicate (β i) i).foldr
    (fun i g x => deriv (fun t : ℝ => g (x + t • EuclideanSpace.single i 1)) 0) u

set_option linter.style.formal_proof_palomar false in
/--
For every `n : ℕ` and every complex polynomial `P : MvPolynomial (Fin n) ℂ`, if `recipPoly n P` is
locally Lebesgue integrable on `ℝⁿ`, then the distribution `φ ↦ ∫ x, recipPoly n P x * φ x` extends
from compactly supported Schwartz functions to a continuous `ℂ`-linear functional on `𝓢(ℝⁿ, ℂ)`,
answering [mathoverflow/263092](https://mathoverflow.net/questions/263092) in the affirmative.
-/
@[category research solved, question, AMS 32 46, formal_proof using lean4 at
  "https://github.com/shubhamphal/mathoverflow-263092/blob/6c559780c5418b3cb75ae2f50838bf425852da9d/Mathoverflow263092.lean#L4446"]
theorem mathoverflow_263092 :
    ∀ (n : ℕ) (P : MvPolynomial (Fin n) ℂ),
      MeasureTheory.LocallyIntegrable (recipPoly n P) →
      ∃ L : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ →L[ℂ] ℂ,
        ∀ φ : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ, HasCompactSupport (⇑φ) →
          L φ = ∫ x, recipPoly n P x * φ x := by
  sorry

set_option linter.style.formal_proof_palomar false in
/--
Global Schwartz integrability strengthening of
[mathoverflow/263092](https://mathoverflow.net/questions/263092): whenever `recipPoly n P` is
locally integrable on `ℝⁿ`, the product `x ↦ recipPoly n P x * φ x` is globally Lebesgue integrable
for every `φ ∈ 𝓢(ℝⁿ, ℂ)`, and `L(φ) = ∫ x, recipPoly n P x * φ x` is continuous and `ℂ`-linear on
the entire Schwartz space `𝓢(ℝⁿ, ℂ)`.
-/
@[category research solved, AMS 32 46, formal_proof using lean4 at
  "https://github.com/shubhamphal/mathoverflow-263092/blob/6c559780c5418b3cb75ae2f50838bf425852da9d/Mathoverflow263092.lean#L4359"]
theorem mathoverflow_263092.variants.all_schwartz (n : ℕ) (P : MvPolynomial (Fin n) ℂ)
    (hloc : LocallyIntegrable (recipPoly n P)) :
    ∃ L : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ →L[ℂ] ℂ,
      ∀ φ : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ,
        Integrable (fun x => recipPoly n P x * φ x) ∧
        L φ = ∫ x, recipPoly n P x * φ x := by
  sorry

set_option linter.style.formal_proof_palomar false in
/--
Weighted global `L¹` integrability for arbitrary negative powers `‖P(x)‖^{-β}` (`β > 0`): if
`‖P(x)‖^{-β}` (set to `0` on the real zero locus) is locally integrable on `ℝⁿ`, then
`‖P(x)‖^{-β} (1 + ‖x‖²)^{-M}` is globally Lebesgue integrable on `ℝⁿ` for some `M : ℕ`.
-/
@[category research solved, AMS 32 46, formal_proof using lean4 at
  "https://github.com/shubhamphal/mathoverflow-263092/blob/6c559780c5418b3cb75ae2f50838bf425852da9d/Mathoverflow263092.lean#L4272"]
theorem mathoverflow_263092.variants.integrable_rpow_norm_poly_weight (n : ℕ)
    (P : MvPolynomial (Fin n) ℂ) {β : ℝ} (hβ : 0 < β)
    (hloc : LocallyIntegrable (fun x : EuclideanSpace ℝ (Fin n) =>
      if evalComplexPoly n P x = 0 then (0 : ℝ) else ‖evalComplexPoly n P x‖ ^ (-β))) :
    ∃ M : ℕ, Integrable (fun x : EuclideanSpace ℝ (Fin n) =>
      (if evalComplexPoly n P x = 0 then (0 : ℝ) else ‖evalComplexPoly n P x‖ ^ (-β)) *
        ((1 : ℝ) + ‖x‖ ^ 2) ^ (-(M : ℝ))) := by
  sorry

set_option linter.style.formal_proof_palomar false in
/--
Global real Bernstein–Sato polynomial functional equation (Bernstein, *Funct. Anal. Appl.* 6,
1972): for every nonzero polynomial `F ∈ ℝ[x₁, ..., xₙ]`, there exist a nonzero polynomial
`b ∈ ℝ[s]`, an integer `D : ℕ`, a finite set `S` of multi-index pairs `(γ, β)` with `|β| ≤ D`, and
coefficients `q(γ, β) ∈ ℝ[s]` such that `D(s, x, ∂ₓ)(F(x)_+^{s+1}) = b(s) F(x)_+^s` pointwise on
`ℝⁿ` for all `s ∈ ℂ` with `Re(s) > D`.
-/
@[category research solved, AMS 16 32 46, formal_proof using lean4 at
  "https://github.com/shubhamphal/mathoverflow-263092/blob/6c559780c5418b3cb75ae2f50838bf425852da9d/Mathoverflow263092.lean#L4133"]
theorem mathoverflow_263092.variants.bernstein_sato_functional_equation (n : ℕ)
    (F : MvPolynomial (Fin n) ℝ) (hF : F ≠ 0) :
    ∃ (b : Polynomial ℝ) (D : ℕ) (S : Finset ((Fin n → ℕ) × (Fin n → ℕ)))
      (q : (Fin n → ℕ) × (Fin n → ℕ) → Polynomial ℝ),
      b ≠ 0 ∧
      (∀ p ∈ S, ∑ i, p.2 i ≤ D) ∧
      ∀ (s : ℂ), (D : ℝ) < s.re → ∀ (x : EuclideanSpace ℝ (Fin n)),
        (∑ p ∈ S, Polynomial.aeval s (q p) * (∏ i, (x i : ℂ) ^ p.1 i) *
            multiPartial p.2
              (fun y => if 0 < MvPolynomial.eval (fun i => y i) F
                then ((MvPolynomial.eval (fun i => y i) F : ℝ) : ℂ) ^ (s + 1) else 0) x) =
          Polynomial.aeval s b *
            (if 0 < MvPolynomial.eval (fun i => x i) F
              then ((MvPolynomial.eval (fun i => x i) F : ℝ) : ℂ) ^ s else 0) := by
  sorry

end Mathoverflow263092
