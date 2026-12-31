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
# Catalan's equation over the Eisenstein integers $\mathbb{Z}[\zeta_3]$

Brindza, Győry, and Tijdeman [BGT86] proved effective finiteness for non-unit solutions to the
Catalan equation $\alpha^m - \beta^n = 1$ ($m, n \ge 2$, $(m, n) \ne (2, 2)$) over the ring of
integers of any algebraic number field. Over the Eisenstein integers $\mathbb{Z}[\zeta_3]$
($\zeta_3^2 + \zeta_3 + 1 = 0$), two arithmetic phenomena absent over $\mathbb{Z}$ and
$\mathbb{Z}[i]$ occur:

1. Because $(-\zeta_3) + (-\zeta_3^2) = 1$, cyclotomic units yield infinite exponent families of
   unit solutions whenever $3 \nmid m$ and $3 \nmid n$.
2. Because $9 = (1 + 2\zeta_3)^4$ ramifies with index $2$ above $3$ ($\rho = 1 + 2\zeta_3$,
   $\rho^2 = -3$), the rational Catalan identity $3^2 - 2^3 = 1$ promotes to a genuine
   high-exponent $(4, 3)$ family $(\pm \rho)^4 - (2\zeta_3^j)^3 = 9 - 8 = 1$ ($j \in \{0, 1, 2\}$).

Conjecturally, apart from cyclotomic unit solutions, these `12` solutions at $(m, n) \in \{(2, 3),
(4, 3)\}$ exhaust all nonzero solutions to $\alpha^m - \beta^n = 1$ in $\mathbb{Z}[\zeta_3]$ across
every $m, n \ge 2$ [Xi26].

*References:*
- [BGT86] B. Brindza, K. Győry, and R. Tijdeman,
  [On the Catalan equation over algebraic number fields](https://doi.org/10.1515/crll.1986.367.90),
  *J. Reine Angew. Math.* **367** (1986), 90–102.
- [Xi26] W. Xie,
  [The Generalized Signed Catalan Equation over the Eisenstein Integers: Complete Classification via
  Arithmetic Tensor Geometry and Lean 4 Formalization](https://doi.org/10.5281/zenodo.25600132),
  [hexagon:2612.05561](https://hexagonmath.org/2612.05561) (`v2.0.0`, 2026).
-/

@[expose] public section

namespace EisensteinCatalan

/-- The ring of Eisenstein integers $\mathbb{Z}[\omega]$ with $\omega^2 = -1 - \omega$
($\omega^2 + \omega + 1 = 0$), represented via `QuadraticAlgebra ℤ (-1) (-1)`. -/
abbrev EisensteinInt : Type := QuadraticAlgebra ℤ (-1) (-1)

/-- The primitive third root of unity $\omega = \zeta_3 \in \mathbb{Z}[\zeta_3]$. -/
def omega : EisensteinInt := QuadraticAlgebra.omega

/-- The conjugate primitive third root of unity $\omega^2 = -1 - \omega \in \mathbb{Z}[\zeta_3]$. -/
def omegaSq : EisensteinInt := ⟨-1, -1⟩

/-- The unique ramified prime $\rho = 1 + 2\omega \in \mathbb{Z}[\zeta_3]$ above $3$, satisfying
$\rho^2 = -3$ and $\rho^4 = 9$. -/
def rho : EisensteinInt := ⟨1, 2⟩

/-- A sign $\varepsilon \in \{1, -1\}$. -/
def IsSign (s : ℤ) : Prop := s = 1 ∨ s = -1

/-- Cyclotomic unit solutions $(\alpha, \beta) \in (\mathbb{Z}[\zeta_3]^\times)^2$ to
$\varepsilon \alpha^m + \delta \beta^n = 1$, arising from the fundamental identity
$(-\omega) + (-\omega^2) = 1$. -/
def IsUnitCatalanSol (m n : ℕ) (ε δ : ℤ) (α β : EisensteinInt) : Prop :=
  IsUnit α ∧ IsUnit β ∧
  (((ε : EisensteinInt) * α ^ m = -omega ∧ (δ : EisensteinInt) * β ^ n = -omegaSq) ∨
   ((ε : EisensteinInt) * α ^ m = -omegaSq ∧ (δ : EisensteinInt) * β ^ n = -omega))

/-- The `12` non-unit solutions $(m, n, \alpha, \beta)$ with $m, n \ge 2$ to the classical Catalan
equation $\alpha^m - \beta^n = 1$ in $\mathbb{Z}[\zeta_3] \setminus \{0\}$, lying at $(2, 3)$ and
the ramified $(4, 3)$ promotion of $9 - 8 = 1$ [Xi26, Corollary 1.3]. -/
def IsNonUnitClassicalSol (m n : ℕ) (α β : EisensteinInt) : Prop :=
  (m = 2 ∧ n = 3 ∧ (α = 3 ∨ α = -3) ∧
    (β = 2 ∨ β = 2 * omega ∨ β = 2 * omegaSq)) ∨
  (m = 4 ∧ n = 3 ∧ (α = rho ∨ α = -rho) ∧
    (β = 2 ∨ β = 2 * omega ∨ β = 2 * omegaSq))

/-- Sanity check: $\omega^2 + \omega + 1 = 0$ and $\omega^2 = -1 - \omega$ in `EisensteinInt`. -/
@[category test, AMS 11]
theorem omega_sq_add_omega_add_one : omega ^ 2 + omega + 1 = 0 ∧ omega ^ 2 = omegaSq := by
  constructor <;> (ext <;> decide)

/-- Sanity check: $\rho^2 = -3$ for $\rho = 1 + 2\omega$. -/
@[category test, AMS 11]
theorem rho_sq_eq_neg_three : rho ^ 2 = -3 := by
  ext <;> decide

/-- Sanity check: the ramified high-exponent $(4, 3)$ solution $(1 + 2\omega)^4 - 2^3 = 9 - 8 = 1$
in $\mathbb{Z}[\zeta_3]$. -/
@[category test, AMS 11]
theorem ramified_four_three_sol : rho ^ 4 - (2 : EisensteinInt) ^ 3 = 1 := by
  ext <;> decide

/-- **Complete classical Catalan classification over $\mathbb{Z}[\zeta_3]$** [BGT86, Xi26]. Across
all exponents $m, n \ge 2$ and nonzero Eisenstein integers
$\alpha, \beta \in \mathbb{Z}[\zeta_3] \setminus \{0\}$, $\alpha^m - \beta^n = 1$ holds if and only
if $(\alpha, \beta)$ is either a cyclotomic unit solution (`IsUnitCatalanSol m n 1 (-1) α β`) or
one of the `12` non-unit solutions at $(2, 3)$ and $(4, 3)$ (`IsNonUnitClassicalSol m n α β`). -/
@[category research open, AMS 11]
theorem eisenstein_catalan_classical (m n : ℕ) (α β : EisensteinInt)
    (hm : 2 ≤ m) (hn : 2 ≤ n) (hα : α ≠ 0) (hβ : β ≠ 0) :
    α ^ m - β ^ n = 1 ↔
      IsUnitCatalanSol m n 1 (-1) α β ∨ IsNonUnitClassicalSol m n α β := by
  sorry

/-- Cyclotomic unit solutions $(\alpha, \beta) \in (\mathbb{Z}[\zeta_3]^\times)^2$ to
$\varepsilon \alpha^m + \delta \beta^n = 1$ ($m, n \ge 2$, $\varepsilon, \delta \in \{1, -1\}$)
exist if and only if $3 \nmid m$, $3 \nmid n$, $(2 \mid m \Rightarrow \varepsilon = -1)$, and
$(2 \mid n \Rightarrow \delta = -1)$ [Xi26, Lemma 2.1] (formalised as
`EisensteinCatalanChallenge.chal_lemma1_unit_solutions_exist_iff` in
`PALOMAR-2026-12-22-000093`, version 2). -/
@[category research solved, AMS 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-22-000093&version=2"]
theorem eisenstein_catalan_classical.variants.unit_solutions_exist_iff
    (m n : ℕ) (ε δ : ℤ) (hm : 2 ≤ m) (hn : 2 ≤ n) (hε : IsSign ε) (hδ : IsSign δ) :
    (∃ α β : EisensteinInt, IsUnit α ∧ IsUnit β ∧
      (ε : EisensteinInt) * α ^ m + (δ : EisensteinInt) * β ^ n = 1) ↔
      ¬ (3 ∣ m) ∧ ¬ (3 ∣ n) ∧ (2 ∣ m → ε = -1) ∧ (2 ∣ n → δ = -1) := by
  sorry

/-- For all signs $\varepsilon, \delta \in \{1, -1\}$, the cubic Catalan/Fermat equation
$\varepsilon \alpha^3 + \delta \beta^3 = 1$ has no solutions in
$\mathbb{Z}[\zeta_3] \setminus \{0\}$ via Gauss's cyclotomic infinite descent modulo $\rho^4 = 9$
[Xi26, Proposition 3.1] (formalised as
`EisensteinCatalanChallenge.chal_prop2_no_signed_catalan_3_3` in
`PALOMAR-2026-12-22-000093`, version 2). -/
@[category research solved, AMS 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-22-000093&version=2"]
theorem eisenstein_catalan_classical.variants.signed_three_three
    (ε δ : ℤ) (α β : EisensteinInt) (hε : IsSign ε) (hδ : IsSign δ) (hα : α ≠ 0) (hβ : β ≠ 0) :
    (ε : EisensteinInt) * α ^ 3 + (δ : EisensteinInt) * β ^ 3 ≠ 1 := by
  sorry

/-- Complete classification of the signed $(2, 3)$ Catalan equation
$\varepsilon \alpha^2 + \delta \beta^3 = 1$ in $\mathbb{Z}[\zeta_3] \setminus \{0\}$
[Xi26, Proposition 3.2(1)] (formalised as
`EisensteinCatalanChallenge.chal_prop3_1_signed_2_3` in `PALOMAR-2026-12-22-000093`, version 2). -/
@[category research solved, AMS 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-22-000093&version=2"]
theorem eisenstein_catalan_classical.variants.signed_two_three
    (ε δ : ℤ) (α β : EisensteinInt) (hε : IsSign ε) (hδ : IsSign δ) (hα : α ≠ 0) (hβ : β ≠ 0) :
    (ε : EisensteinInt) * α ^ 2 + (δ : EisensteinInt) * β ^ 3 = 1 ↔
      ε = 1 ∧ (α = 3 ∨ α = -3) ∧
        (β = (-2 * δ : ℤ) ∨ β = (-2 * δ : ℤ) * omega ∨ β = (-2 * δ : ℤ) * omegaSq) := by
  sorry

/-- Complete classification of the ramified signed $(4, 3)$ Catalan equation
$\varepsilon \alpha^4 + \delta \beta^3 = 1$ in $\mathbb{Z}[\zeta_3] \setminus \{0\}$, yielding
$(\pm \rho)^4 + \delta (-2\delta \omega^j)^3 = 9 - 8 = 1$ via fraction-free $2$- and $3$-isogeny
descents [Xi26, Proposition 3.2(1)] (formalised as
`EisensteinCatalanChallenge.chal_prop3_1_signed_4_3` in `PALOMAR-2026-12-22-000093`, version 2). -/
@[category research solved, AMS 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-22-000093&version=2"]
theorem eisenstein_catalan_classical.variants.signed_four_three
    (ε δ : ℤ) (α β : EisensteinInt) (hε : IsSign ε) (hδ : IsSign δ) (hα : α ≠ 0) (hβ : β ≠ 0) :
    (ε : EisensteinInt) * α ^ 4 + (δ : EisensteinInt) * β ^ 3 = 1 ↔
      ε = 1 ∧ (α = rho ∨ α = -rho) ∧
        (β = (-2 * δ : ℤ) ∨ β = (-2 * δ : ℤ) * omega ∨ β = (-2 * δ : ℤ) * omegaSq) := by
  sorry

/-- The equation $\alpha^2 + \beta^4 = 1$ has no solutions in
$\mathbb{Z}[\zeta_3] \setminus \{0\}$ [Xi26, Proposition 3.2(2)] (formalised as
`EisensteinCatalanChallenge.chal_prop3_2_no_alpha2_plus_beta4_eq_one` in
`PALOMAR-2026-12-22-000093`, version 2). -/
@[category research solved, AMS 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-22-000093&version=2"]
theorem eisenstein_catalan_classical.variants.sq_add_fourth_ne_one
    (α β : EisensteinInt) (hα : α ≠ 0) (hβ : β ≠ 0) :
    α ^ 2 + β ^ 4 ≠ 1 := by
  sorry

/-- For every prime $p \ge 5$ and nonzero $\gamma_1, \gamma_2 \in \mathbb{Z}[\zeta_3] \setminus \{0\}$,
$\gamma_2^p - \gamma_1^p = 1$ forces both $\gamma_1$ and $\gamma_2$ to be cyclotomic units
[Xi26, Proposition 3.3(1)] (formalised as
`EisensteinCatalanChallenge.chal_prop4_same_odd_prime_diff_one` in
`PALOMAR-2026-12-22-000093`, version 2). -/
@[category research solved, AMS 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-22-000093&version=2"]
theorem eisenstein_catalan_classical.variants.same_odd_prime_diff_one
    (p : ℕ) (γ₁ γ₂ : EisensteinInt) (hp : p.Prime) (h5 : 5 ≤ p) (hγ₁ : γ₁ ≠ 0) (hγ₂ : γ₂ ≠ 0)
    (heq : γ₂ ^ p - γ₁ ^ p = 1) :
    IsUnit γ₁ ∧ IsUnit γ₂ := by
  sorry

/-- For every prime $p \ge 5$ and signs $\varepsilon, \delta \in \{1, -1\}$, the mixed $(3, p)$
signed Catalan equation $\varepsilon \alpha^3 + \delta \beta^p = 1$ has no solutions in
$\mathbb{Z}[\zeta_3] \setminus \{0\}$ (with no auxiliary divisibility restriction)
[Xi26, Proposition 3.4] (formalised as `EisensteinCatalanChallenge.chal_prop5_no_mixed_3_p` in
`PALOMAR-2026-12-22-000093`, version 2). -/
@[category research solved, AMS 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-22-000093&version=2"]
theorem eisenstein_catalan_classical.variants.signed_three_prime
    (p : ℕ) (ε δ : ℤ) (α β : EisensteinInt) (hp : p.Prime) (h5 : 5 ≤ p)
    (hε : IsSign ε) (hδ : IsSign δ) (hα : α ≠ 0) (hβ : β ≠ 0) :
    (ε : EisensteinInt) * α ^ 3 + (δ : EisensteinInt) * β ^ p ≠ 1 := by
  sorry

/-- For every $k \ge 1$, the equation $\alpha^{2k} - \beta^2 = 1$ has no solutions in
$\mathbb{Z}[\zeta_3] \setminus \{0\}$ [Xi26, Theorem 1.2(3)] (formalised as
`EisensteinCatalanChallenge.chal_theorem2_part3_even_minus_sq` in
`PALOMAR-2026-12-22-000093`, version 2). -/
@[category research solved, AMS 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-22-000093&version=2"]
theorem eisenstein_catalan_classical.variants.even_pow_sub_sq
    (k : ℕ) (α β : EisensteinInt) (hk : 1 ≤ k) (hα : α ≠ 0) (hβ : β ≠ 0) :
    α ^ (2 * k) - β ^ 2 ≠ 1 := by
  sorry

end EisensteinCatalan
