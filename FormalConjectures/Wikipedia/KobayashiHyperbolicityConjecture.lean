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
# Kobayashi's Hyperbolicity Conjecture

A complex manifold is *Kobayashi hyperbolic* if its Kobayashi pseudometric is nondegenerate.
By Brody's theorem, a compact complex manifold is Kobayashi hyperbolic if and only if it admits
no nonconstant holomorphic map from $\mathbb{C}$ (an *entire curve*).

Kobayashi conjectured that a very general hypersurface of $\mathbb{P}^n$ of sufficiently high
degree is Kobayashi hyperbolic. A sharper form predicts that for $n \ge 3$ and $d \ge 2n - 1$,
a very general hypersurface of degree $d$ in $\mathbb{P}^n$ is Kobayashi hyperbolic. Here *very
general* means outside a countable union of proper closed algebraic subsets of the space of
homogeneous polynomials of degree $d$. The bound $2n - 1$ is essentially sharp: for $n \ge 3$
every hypersurface of degree at most $2n - 3$ contains a line.

Since holomorphic line bundles on $\mathbb{C}$ are trivial, every entire curve in $\mathbb{P}^n$
is given by $n + 1$ entire functions with no common zero, unique up to multiplication by a
nowhere vanishing entire function.

*References:*
- S. Kobayashi, *Hyperbolic Manifolds and Holomorphic Mappings*, 2nd ed., World Scientific, 2005.
- J.-P. Demailly, *Recent results on the Kobayashi and Green-Griffiths-Lang conjectures*,
  Jpn. J. Math. **15** (2020), 1–120. https://arxiv.org/abs/1801.04765
- B. Guo, L. Hou and S.-Y. Xie, *Kobayashi Hyperbolicity Conjecture*, 2026.
  https://arxiv.org/abs/2612.13488
-/

@[expose] public section

open MvPolynomial

namespace KobayashiHyperbolicityConjecture

/-- The exponents of the monomials of degree $d$ in $n + 1$ variables. These index the
coefficients of a homogeneous polynomial of degree $d$. -/
abbrev Monomials (n d : ℕ) := {m : Fin (n + 1) →₀ ℕ // m.degree = d}

/-- There are finitely many monomials of a given degree. -/
noncomputable instance (n d : ℕ) : Fintype (Monomials n d) :=
  (Finsupp.finite_of_degree_eq d).fintype

/-- The homogeneous polynomial $\sum_m c_m x^m$ of degree $d$ with coefficient vector $c$. -/
noncomputable def polyOfCoeffs {n d : ℕ} (c : Monomials n d → ℂ) :
    MvPolynomial (Fin (n + 1)) ℂ :=
  ∑ m : Monomials n d, monomial m.1 (c m)

/-- A holomorphic map $\mathbb{C} \to \mathbb{P}^n$, given in homogeneous coordinates by
$n + 1$ entire functions with no common zero. -/
def IsEntireCurve (n : ℕ) (f : Fin (n + 1) → ℂ → ℂ) : Prop :=
  (∀ i, Differentiable ℂ (f i)) ∧ ∀ z, ∃ i, f i z ≠ 0

/-- An entire curve in $\mathbb{P}^n$ is nonconstant if it takes two distinct values: for some
$z, w$ and some $i, j$, $f_i(z) f_j(w) \ne f_i(w) f_j(z)$. -/
def IsNonconstantCurve (n : ℕ) (f : Fin (n + 1) → ℂ → ℂ) : Prop :=
  ∃ z w : ℂ, ∃ i j, f i z * f j w ≠ f i w * f j z

/-- The image of the entire curve $f$ lies in the hypersurface $P = 0$. -/
def LiesOn (n : ℕ) (f : Fin (n + 1) → ℂ → ℂ) (P : MvPolynomial (Fin (n + 1)) ℂ) : Prop :=
  ∀ z, eval (fun i => f i z) P = 0

/-- The hypersurface $P = 0$ in $\mathbb{P}^n$ is *Brody hyperbolic*: it contains no nonconstant
entire curve. For hypersurfaces this is equivalent to Kobayashi hyperbolicity by Brody's
theorem. -/
def IsBrodyHyperbolic (n : ℕ) (P : MvPolynomial (Fin (n + 1)) ℂ) : Prop :=
  ∀ f : Fin (n + 1) → ℂ → ℂ, IsEntireCurve n f → LiesOn n f P → ¬ IsNonconstantCurve n f

/-- The zero set of a polynomial function of the coefficients of homogeneous polynomials of
degree $d$. -/
def coeffZeroSet {n d : ℕ} (Q : MvPolynomial (Monomials n d) ℂ) : Set (Monomials n d → ℂ) :=
  {c | eval c Q = 0}

/--
**Kobayashi's hyperbolicity conjecture** (sharper form): for $n \ge 3$ and $d \ge 2n - 1$, a very
general hypersurface of degree $d$ in $\mathbb{P}^n$ is Kobayashi hyperbolic. That is, the set of
coefficients $c$ for which the degree-$d$ hypersurface $\sum_m c_m x^m = 0$ fails to be Brody
hyperbolic is contained in a countable union of zero sets of nonzero polynomial functions of the
coefficients.
-/
@[category research open, AMS 14 32]
theorem kobayashi_hyperbolicity_conjecture (n d : ℕ) (hn : 3 ≤ n) (hd : 2 * n - 1 ≤ d) :
    ∃ Q : ℕ → MvPolynomial (Monomials n d) ℂ, (∀ k, Q k ≠ 0) ∧
      {c : Monomials n d → ℂ | ¬ IsBrodyHyperbolic n (polyOfCoeffs c)} ⊆
        ⋃ k, coeffZeroSet (Q k) := by
  sorry

/-- The constant curve at the coordinate point $[1 : 0 : \dots : 0]$ is an entire curve. -/
@[category test, AMS 14 32]
theorem isEntireCurve_const (n : ℕ) :
    IsEntireCurve n (fun i _ => if i = 0 then 1 else 0) :=
  ⟨fun _ => differentiable_const _, fun _ => ⟨0, by simp⟩⟩

/-- A constant curve is not nonconstant. -/
@[category test, AMS 14 32]
theorem not_isNonconstantCurve_const (n : ℕ) (v : Fin (n + 1) → ℂ) :
    ¬ IsNonconstantCurve n (fun i _ => v i) := by
  rintro ⟨z, w, i, j, h⟩
  exact h rfl

/-- The line $z \mapsto [1 : z : 0 : \dots : 0]$ is an entire curve in $\mathbb{P}^n$ for
$n \ge 1$. -/
@[category test, AMS 14 32]
theorem isEntireCurve_line (n : ℕ) :
    IsEntireCurve n (fun i z => if i = 0 then 1 else if i = 1 then z else 0) :=
  ⟨fun i => by dsimp only; split_ifs <;> fun_prop, fun _ => ⟨0, by simp⟩⟩

/-- The line $z \mapsto [1 : z : 0 : \dots : 0]$ is nonconstant when $n \ge 1$. -/
@[category test, AMS 14 32]
theorem isNonconstantCurve_line (n : ℕ) (hn : 1 ≤ n) :
    IsNonconstantCurve n (fun i z => if i = 0 then 1 else if i = 1 then z else 0) := by
  refine ⟨0, 1, 0, ⟨1, by omega⟩, ?_⟩
  have h1 : (⟨1, by omega⟩ : Fin (n + 1)) ≠ 0 := by simp [Fin.ext_iff]
  have h2 : (⟨1, by omega⟩ : Fin (n + 1)) = 1 := Fin.ext (by simp [Nat.mod_eq_of_lt (show 1 < n + 1 by omega)])
  have h3 : n ≠ 0 := by omega
  simp [h2, h3]

/-- The coefficient vector of a homogeneous polynomial of degree $d$ recovers it. -/
@[category API, AMS 14 32]
theorem polyOfCoeffs_coeff {n d : ℕ} (P : MvPolynomial (Fin (n + 1)) ℂ)
    (hP : P.IsHomogeneous d) : polyOfCoeffs (fun m : Monomials n d => P.coeff m.1) = P := by
  classical
  ext u
  unfold polyOfCoeffs
  rw [coeff_sum]
  simp only [coeff_monomial]
  by_cases hu : u.degree = d
  · rw [Finset.sum_eq_single (⟨u, hu⟩ : Monomials n d)]
    · simp
    · intro m _ hm
      have : m.1 ≠ u := fun h => hm (Subtype.ext h)
      simp [this]
    · simp
  · rw [hP.coeff_eq_zero hu]
    exact Finset.sum_eq_zero fun m _ => by
      have : m.1 ≠ u := fun h => hu (h ▸ m.2)
      simp [this]

/-- Every curve lies on the hypersurface defined by the zero polynomial, so it is not Brody
hyperbolic. -/
@[category test, AMS 14 32]
theorem not_isBrodyHyperbolic_zero (n : ℕ) (hn : 1 ≤ n) :
    ¬ IsBrodyHyperbolic n (0 : MvPolynomial (Fin (n + 1)) ℂ) := by
  intro h
  exact h _ (isEntireCurve_line n) (fun z => by simp) (isNonconstantCurve_line n hn)

/-- A constant curve lies on the hypersurface $X_i = 0$ whenever its $i$-th coordinate vanishes. -/
@[category test, AMS 14 32]
theorem liesOn_const (n : ℕ) (i : Fin (n + 1)) (v : Fin (n + 1) → ℂ) (hv : v i = 0) :
    LiesOn n (fun j _ => v j) (X i) := by
  intro z
  simpa using hv

/-- The zero coefficient vector gives the zero polynomial. -/
@[category test, AMS 14 32]
theorem polyOfCoeffs_zero (n d : ℕ) : polyOfCoeffs (0 : Monomials n d → ℂ) = 0 := by
  simp [polyOfCoeffs]

end KobayashiHyperbolicityConjecture
