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
# The Hilali conjecture

Hilali conjectured that a simply connected rationally elliptic space satisfies
$\dim_{\mathbb{Q}}(\pi_*(X) \otimes \mathbb{Q}) \le \dim_{\mathbb{Q}} H_*(X; \mathbb{Q})$.
Equivalently, a simply connected elliptic minimal Sullivan model $(\Lambda V, d)$ satisfies
$\dim V \le \dim H^*(\Lambda V, d)$.
The bound is sharp for even spheres and for products of one or two even spheres.
It holds for formal spaces, pure elliptic spaces, models with $\dim V \le 4$, and elliptic spaces
of formal dimension at most $20$ (see Yokura, §7). The general conjecture remains open.

*References:*
* M. R. Hilali, *Action du tore $\mathbb{T}^n$ sur les espaces simplement connexes*,
  Ph.D. thesis, Université Catholique de Louvain, 1990.
* Y. Félix and S. Halperin, *Rational homotopy theory via Sullivan models: a survey*,
  ICCM Not. 5 (2017).
* S. Yokura, *Hilali conjecture and complex algebraic varieties*, Asian J. Math. 29 (2025),
  27–50, arXiv:2407.06548.
-/

@[expose] public section

namespace HilaliConjecture

/-- A finite simply connected graded basis: every generator has degree at least `2`. -/
structure Basis where
  card : ℕ
  deg : Fin card → ℕ
  two_le : ∀ i, 2 ≤ deg i

/-- An exponent vector is admissible when every odd generator has exponent at most `1`. -/
def Admissible (B : Basis) (e : Fin B.card → ℕ) : Prop :=
  ∀ i, Odd (B.deg i) → e i ≤ 1

/-- Admissible monomials in the free graded-commutative algebra. -/
abbrev Monomial (B : Basis) := {e : Fin B.card → ℕ // Admissible B e}

/-- The free graded-commutative algebra $\Lambda V$ on a finite basis. -/
abbrev FreeAlg (B : Basis) := Monomial B →₀ ℚ

/-- The degree of a monomial. -/
def monDeg {B : Basis} (e : Monomial B) : ℕ :=
  ∑ i, e.1 i * B.deg i

/-- Two monomials overlap on an odd generator. -/
def OddOverlap {B : Basis} (e f : Monomial B) : Prop :=
  ∃ i, Odd (B.deg i) ∧ e.1 i ≠ 0 ∧ f.1 i ≠ 0

noncomputable instance {B : Basis} (e f : Monomial B) : Decidable (OddOverlap e f) :=
  Classical.dec _

/-- The sum of two exponent vectors. -/
def addExp {B : Basis} (e f : Monomial B) : Fin B.card → ℕ :=
  fun i => e.1 i + f.1 i

@[category test, AMS 55]
lemma addExp_admissible {B : Basis} {e f : Monomial B} (h : ¬ OddOverlap e f) :
    Admissible B (addExp e f) := by
  intro i hi
  have he : e.1 i ≤ 1 := e.2 i hi
  have hf : f.1 i ≤ 1 := f.2 i hi
  have hzero : e.1 i = 0 ∨ f.1 i = 0 := by
    by_contra hne
    push Not at hne
    exact h ⟨i, hi, hne.1, hne.2⟩
  rcases hzero with h0 | h0 <;> simp [addExp, h0, he, hf]

/-- The Koszul sign of multiplying two monomials in index order. -/
def inversionCount {B : Basis} (e f : Monomial B) : ℕ :=
  ∑ i : Fin B.card, ∑ j : Fin B.card,
    if j < i ∧ Odd (B.deg i) ∧ Odd (B.deg j) ∧ e.1 i ≠ 0 ∧ f.1 j ≠ 0 then 1 else 0

/-- The signed product of two monomials. -/
noncomputable def mulMonomial {B : Basis} (e f : Monomial B) : FreeAlg B :=
  if h : OddOverlap e f then 0
  else Finsupp.single ⟨addExp e f, addExp_admissible h⟩ ((-1 : ℚ) ^ inversionCount e f)

/-- Multiplication in $\Lambda V$. -/
noncomputable def mul {B : Basis} (x y : FreeAlg B) : FreeAlg B :=
  x.sum fun e a => y.sum fun f b => (a * b) • mulMonomial e f

/-- The generator corresponding to a basis vector. -/
noncomputable def generator (B : Basis) (i : Fin B.card) : FreeAlg B :=
  Finsupp.single ⟨Pi.single i 1, fun j hj => by
    by_cases h : j = i
    · subst h
      simp
    · simp [h]⟩ 1

/-- A monomial has word length at least `2`. -/
def WordLengthAtLeastTwo {B : Basis} (e : Monomial B) : Prop :=
  2 ≤ ∑ i, e.1 i

/-- A cochain is homogeneous of degree `n`. -/
def IsHomogeneous {B : Basis} (x : FreeAlg B) (n : ℕ) : Prop :=
  ∀ e ∈ x.support, monDeg e = n

/--
A simply connected minimal Sullivan model of finite type.
The differential raises degree by `1`, squares to zero, obeys the graded Leibniz rule, and is
minimal. Cohomology is finite-dimensional.
-/
structure MinimalSullivanModel where
  basis : Basis
  diff : FreeAlg basis →ₗ[ℚ] FreeAlg basis
  diff_sq : diff.comp diff = 0
  diff_degree : ∀ x n, IsHomogeneous x n → IsHomogeneous (diff x) (n + 1)
  leibniz : ∀ x y nx ny, IsHomogeneous x nx → IsHomogeneous y ny →
    diff (mul x y) = mul (diff x) y + ((-1 : ℚ) ^ nx) • mul x (diff y)
  minimal : ∀ i, ∀ e ∈ (diff (generator basis i)).support, WordLengthAtLeastTwo e
  cohomology_finite :
    FiniteDimensional ℚ
      (LinearMap.ker diff ⧸ (LinearMap.range diff).comap (LinearMap.ker diff).subtype)

/-- The total cohomology dimension $\dim H^*(\Lambda V, d)$, computed as $\dim(\ker d / \operatorname{im} d)$. -/
noncomputable def cohomDim (M : MinimalSullivanModel) : ℕ :=
  Module.finrank ℚ
    (LinearMap.ker M.diff ⧸ (LinearMap.range M.diff).comap (LinearMap.ker M.diff).subtype)

/--
**The Hilali conjecture.**

Every simply connected elliptic minimal Sullivan model satisfies $\dim V \le \dim H^*(\Lambda V, d)$.
-/
@[category research open, AMS 55]
theorem hilali_conjecture (M : MinimalSullivanModel) : M.basis.card ≤ cohomDim M := by
  sorry

/-- If the differential is zero, cohomology is the whole algebra. -/
@[category test, AMS 55]
lemma cohomDim_zero_diff {M : Type*} [AddCommGroup M] [Module ℚ M] [Module.Finite ℚ M] :
    Module.finrank ℚ
        (LinearMap.ker (0 : M →ₗ[ℚ] M) ⧸
          (LinearMap.range (0 : M →ₗ[ℚ] M)).comap (LinearMap.ker (0 : M →ₗ[ℚ] M)).subtype) =
      Module.finrank ℚ M := by
  have hbot :
      (LinearMap.range (0 : M →ₗ[ℚ] M)).comap (LinearMap.ker (0 : M →ₗ[ℚ] M)).subtype = ⊥ := by
    ext x
    simp
  have hker : LinearMap.ker (0 : M →ₗ[ℚ] M) = ⊤ := LinearMap.ker_zero
  let e :=
    ((LinearMap.range (0 : M →ₗ[ℚ] M)).comap
        (LinearMap.ker (0 : M →ₗ[ℚ] M)).subtype).quotEquivOfEqBot hbot |>.trans
      (LinearEquiv.ofEq _ _ hker) |>.trans Submodule.topEquiv
  exact e.finrank_eq

/-! ### Sanity checks using the actual definitions -/

/-- The minimal Sullivan model of a point: the empty basis with zero differential. -/
noncomputable def pointModel : MinimalSullivanModel where
  basis := { card := 0, deg := Fin.elim0, two_le := fun i => i.elim0 }
  diff := 0
  diff_sq := by simp
  diff_degree := by intro x n _; simp [IsHomogeneous]
  leibniz := by intro x y nx ny _ _; simp [mul]
  minimal := fun i => i.elim0
  cohomology_finite := by
    have : Unique (Monomial { card := 0, deg := Fin.elim0, two_le := fun i => i.elim0 }) :=
      { default := ⟨fun i => i.elim0, fun i => i.elim0⟩
        uniq := fun e => Subtype.ext (funext fun i => i.elim0) }
    infer_instance

/-- The point has no generators. -/
@[category test, AMS 55]
theorem pointModel_basis_card : pointModel.basis.card = 0 := rfl

/-- The point has cohomology dimension `1`, so it satisfies the Hilali bound. -/
@[category test, AMS 55]
theorem pointModel_cohomDim : cohomDim pointModel = 1 := by
  have hU : Unique (Monomial pointModel.basis) :=
    { default := ⟨fun i => i.elim0, fun i => i.elim0⟩
      uniq := fun e => Subtype.ext (funext fun i => i.elim0) }
  have : Finite (Monomial pointModel.basis) :=
    Finite.of_injective (fun _ => ()) fun a b _ => (hU.uniq a).trans (hU.uniq b).symm
  let := Fintype.ofFinite (Monomial pointModel.basis)
  unfold cohomDim
  rw [show pointModel.diff = 0 from rfl, cohomDim_zero_diff, Module.finrank_finsupp_self,
    ← Nat.card_eq_fintype_card, Nat.card_unique]

end HilaliConjecture
