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

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Order.Lattice.Nat

@[expose] public section

/-!
# Yannakakis's Extended Formulations Factorization Theorem & Nonnegative Rank Lower Bounds

This file formalizes the foundations of **extended formulations** and **nonnegative matrix
factorizations**, centered on Mihalis Yannakakis's (1988, 1991) celebrated Factorization Theorem
and the resulting lower-bound machinery for linear programming extension complexity:

1. **Nonnegative matrices, nonnegative factorizations, and nonnegative rank**:
   For an ordered field `K`, we define `IsNonneg M`, `HasNonnegFact M r`, and `nonnegRank M`,
   and establish monotonicity, row/column dimension bounds, transpose invariance, submatrix
   monotonicity, and subadditivity.

2. **Polytope slack matrices and Yannakakis's Factorization Theorem**:
   Given a polytope represented by vertices `v : ι → Fin d → K` and valid linear inequalities
   `A x ≤ b` (`A : Matrix κ (Fin d) K`, `b : κ → K`), its slack matrix is
   `slackMatrix A b v i j = b j - (A *ᵥ v i) j`.
   We define a linear `ExtendedFormulation A b v r` consisting of `p` linear equalities
   `C x + D y = g` and `r` linear inequalities `E x + F y ≤ h`, together with primal vertex lifts
   and dual Farkas/LP certificates for every facet inequality, and prove:
   - Projection soundness (`ExtendedFormulation.projection_valid`) and convex-hull lifting
     (`ExtendedFormulation.lifts_convexComb`).
   - **Yannakakis's Factorization Theorem (`yannakakis_factorization_iff`)**:
     `HasExtendedFormulation A b v r ↔ HasNonnegFact (slackMatrix A b v) r`.
   - Exact identity **`extensionComplexity_eq_nonnegRank`**:
     `extensionComplexity A b v = nonnegRank (slackMatrix A b v)`.

3. **Three lower-bound engines for nonnegative rank**:
   - **Linear-algebraic rank bound (`matrix_rank_le_nonnegRank`)**: `M.rank ≤ nonnegRank M`.
   - **Rectangle cover bound (`rectangleCoverNumber_le_nonnegRank`)**:
     `rectangleCoverNumber M ≤ nonnegRank M`.
   - **Fooling set bound (`foolingSet_card_le_nonnegRank`)**:
     every fooling set `S` for the support of `M` satisfies `S.card ≤ nonnegRank M`.

4. **Concrete exponential lower bounds & structural contrasts**:
   - **Identity matrix**: `nonnegRank (1 : Matrix (Fin m) (Fin m) K) = m`.
   - **Disjointness matrix (`disjMatrix K n`)**: exact rank `(disjMatrix K n).rank = 2 ^ n` and
     exact nonnegative rank `nonnegRank (disjMatrix K n) = 2 ^ n`.
   - **Correlation polytope (`COR(n)`) slack matrix (`corrSlackMatrix K n`)**:
     explicitly realized as a slack matrix of the `n²`-dimensional correlation polytope
     `conv { x xᵀ | x ∈ {0, 1}ⁿ }` with entries `(1 - ⟨x, y⟩)²`, whose ordinary matrix rank is
     only `≤ n² + 1` while its nonnegative rank is bounded below by `n + 1` via an explicit
     fooling set.
   - **Exponential extended-formulation lower bound (`extendedFormulation_exp_lower_bound`)**:
     every polytope containing `disjMatrix K n` as a submatrix of its slack matrix requires
     extension complexity `≥ 2 ^ n`, realized concretely with exact extension complexity `2 ^ n`.
   - **Cross-polytope contrast (`crossPolytope_extensionComplexity_le`)**:
     the `d`-dimensional cross-polytope `B₁ᵈ` has `2 ^ d` facets yet admits an explicit extended
     formulation of size `2 * d`, showing that exponential facet count alone does not force
     exponential extension complexity.

## References

- M. Yannakakis, *Expressing combinatorial optimization problems by linear programs*,
  STOC 1988 / Journal of Computer and System Sciences 43(3) (1991), 441–466.
- S. Fiorini, S. Massar, S. Pokutta, H. R. Tiwary, R. de Wolf, *Exponential lower bounds for
  polytopes in combinatorial optimization*, STOC 2012 / JACM 62(2) (2015), Article 17.
- T. Rothvoß, *The matching polytope has exponential extension complexity*, STOC 2014 /
  JACM 64(6) (2017), Article 41.
-/

namespace ComplexityTheory

open Matrix

section NonnegRank

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {ι κ ι' κ' : Type*}

/-! ### Part 1: Nonnegative Matrices, Nonnegative Factorizations, and Nonnegative Rank -/

/-- A matrix over an ordered field is nonnegative if all of its entries are `≥ 0`. -/
def IsNonneg (M : Matrix ι κ K) : Prop :=
  ∀ i j, 0 ≤ M i j

omit [IsStrictOrderedRing K] in
theorem isNonneg_zero : IsNonneg (0 : Matrix ι κ K) :=
  fun _ _ => le_refl 0

theorem isNonneg_one [DecidableEq ι] : IsNonneg (1 : Matrix ι ι K) := by
  intro i j
  by_cases h : i = j
  · subst h; simp
  · simp [one_apply_ne h]

omit [IsStrictOrderedRing K] in
theorem isNonneg_transpose {M : Matrix ι κ K} (hM : IsNonneg M) : IsNonneg Mᵀ :=
  fun i j => hM j i

omit [IsStrictOrderedRing K] in
theorem isNonneg_submatrix {M : Matrix ι κ K} (hM : IsNonneg M) (f : ι' → ι) (g : κ' → κ) :
    IsNonneg (M.submatrix f g) :=
  fun i j => hM (f i) (g j)

theorem isNonneg_add {M N : Matrix ι κ K} (hM : IsNonneg M) (hN : IsNonneg N) :
    IsNonneg (M + N) :=
  fun i j => add_nonneg (hM i j) (hN i j)

theorem isNonneg_smul {M : Matrix ι κ K} {c : K} (hc : 0 ≤ c) (hM : IsNonneg M) :
    IsNonneg (c • M) :=
  fun i j => mul_nonneg hc (hM i j)

theorem isNonneg_mul {μ : Type*} [Fintype μ] {U : Matrix ι μ K} {V : Matrix μ κ K}
    (hU : IsNonneg U) (hV : IsNonneg V) : IsNonneg (U * V) := by
  intro i j
  rw [Matrix.mul_apply]
  exact Finset.sum_nonneg fun k _ => mul_nonneg (hU i k) (hV k j)

/-- A matrix `M` admits a nonnegative factorization of inner dimension `r` if `M = U * V` for
nonnegative matrices `U : Matrix ι (Fin r) K` and `V : Matrix (Fin r) κ K`. -/
def HasNonnegFact (M : Matrix ι κ K) (r : ℕ) : Prop :=
  ∃ (U : Matrix ι (Fin r) K) (V : Matrix (Fin r) κ K), IsNonneg U ∧ IsNonneg V ∧ U * V = M

theorem hasNonnegFact_isNonneg {M : Matrix ι κ K} {r : ℕ} (h : HasNonnegFact M r) :
    IsNonneg M := by
  rcases h with ⟨U, V, hU, hV, rfl⟩
  exact isNonneg_mul hU hV

omit [IsStrictOrderedRing K] in
theorem hasNonnegFact_zero : HasNonnegFact (0 : Matrix ι κ K) 0 := by
  refine ⟨0, 0, isNonneg_zero, isNonneg_zero, ?_⟩
  ext i j
  simp

omit [IsStrictOrderedRing K] in
theorem hasNonnegFact_mono {M : Matrix ι κ K} {r s : ℕ} (h : HasNonnegFact M r) (hrs : r ≤ s) :
    HasNonnegFact M s := by
  rcases h with ⟨U, V, hU, hV, hUV⟩
  refine ⟨Matrix.of fun i (k : Fin s) => if hk : k.1 < r then U i ⟨k.1, hk⟩ else 0,
    Matrix.of fun (k : Fin s) j => if hk : k.1 < r then V ⟨k.1, hk⟩ j else 0, ?_, ?_, ?_⟩
  · intro i k
    simp only [Matrix.of_apply]
    split_ifs with hk
    · exact hU i ⟨k.1, hk⟩
    · exact le_refl 0
  · intro k j
    simp only [Matrix.of_apply]
    split_ifs with hk
    · exact hV ⟨k.1, hk⟩ j
    · exact le_refl 0
  · ext i j
    rw [← hUV, Matrix.mul_apply, Matrix.mul_apply]
    simp only [Matrix.of_apply]
    calc
      ∑ k : Fin s, (if hk : k.1 < r then U i ⟨k.1, hk⟩ else 0) *
          (if hk : k.1 < r then V ⟨k.1, hk⟩ j else 0)
        = ∑ k : Fin s, if hk : k.1 < r then U i ⟨k.1, hk⟩ * V ⟨k.1, hk⟩ j else 0 := by
            refine Finset.sum_congr rfl fun k _ => ?_
            split_ifs <;> simp
      _ = ∑ k ∈ (Finset.univ : Finset (Fin s)).filter (fun k => k.1 < r),
            if hk : k.1 < r then U i ⟨k.1, hk⟩ * V ⟨k.1, hk⟩ j else 0 := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun k _ => ?_
            split_ifs <;> rfl
      _ = ∑ k : Fin r, U i k * V k j := by
            symm
            refine Finset.sum_nbij (fun k : Fin r => Fin.castLE hrs k) ?_ ?_ ?_ ?_
            · intro k _
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩
            · intro a _ b _ hab
              exact Fin.ext (by simpa [Fin.ext_iff] using hab)
            · intro k hk
              have hk' : k.1 < r := (Finset.mem_filter.mp hk).2
              exact ⟨⟨k.1, hk'⟩, Finset.mem_univ _, Fin.ext rfl⟩
            · intro k _
              simp [k.2]

theorem hasNonnegFact_card_rows [Fintype ι] {M : Matrix ι κ K} (hM : IsNonneg M) :
    HasNonnegFact M (Fintype.card ι) := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  refine ⟨Matrix.of fun i k => if e i = k then 1 else 0,
    Matrix.of fun k j => M (e.symm k) j, ?_, ?_, ?_⟩
  · intro i k
    simp only [Matrix.of_apply]
    split_ifs <;> simp
  · intro k j
    exact hM (e.symm k) j
  · ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.of_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte, Equiv.symm_apply_apply]

omit [IsStrictOrderedRing K] in
theorem hasNonnegFact_transpose_iff {M : Matrix ι κ K} {r : ℕ} :
    HasNonnegFact Mᵀ r ↔ HasNonnegFact M r := by
  constructor
  · rintro ⟨U, V, hU, hV, hUV⟩
    refine ⟨Vᵀ, Uᵀ, isNonneg_transpose hV, isNonneg_transpose hU, ?_⟩
    rw [← Matrix.transpose_mul, hUV, Matrix.transpose_transpose]
  · rintro ⟨U, V, hU, hV, hUV⟩
    refine ⟨Vᵀ, Uᵀ, isNonneg_transpose hV, isNonneg_transpose hU, ?_⟩
    rw [← Matrix.transpose_mul, hUV]

theorem hasNonnegFact_card_cols [Fintype κ] {M : Matrix ι κ K} (hM : IsNonneg M) :
    HasNonnegFact M (Fintype.card κ) :=
  hasNonnegFact_transpose_iff.mp (hasNonnegFact_card_rows (isNonneg_transpose hM))

omit [IsStrictOrderedRing K] in
theorem hasNonnegFact_submatrix {M : Matrix ι κ K} {r : ℕ} (h : HasNonnegFact M r)
    (f : ι' → ι) (g : κ' → κ) : HasNonnegFact (M.submatrix f g) r := by
  rcases h with ⟨U, V, hU, hV, hUV⟩
  refine ⟨U.submatrix f id, V.submatrix id g, isNonneg_submatrix hU f id,
    isNonneg_submatrix hV id g, ?_⟩
  ext i j
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq]
  rw [← hUV, Matrix.mul_apply]

omit [IsStrictOrderedRing K] in
theorem hasNonnegFact_add {M N : Matrix ι κ K} {r s : ℕ}
    (hM : HasNonnegFact M r) (hN : HasNonnegFact N s) : HasNonnegFact (M + N) (r + s) := by
  rcases hM with ⟨U₁, V₁, hU₁, hV₁, rfl⟩
  rcases hN with ⟨U₂, V₂, hU₂, hV₂, rfl⟩
  refine ⟨Matrix.of fun i (k : Fin (r + s)) => Fin.addCases (U₁ i) (U₂ i) k,
    Matrix.of fun (k : Fin (r + s)) j => Fin.addCases (fun a => V₁ a j) (fun b => V₂ b j) k,
    ?_, ?_, ?_⟩
  · intro i k
    refine Fin.addCases (fun a => ?_) (fun b => ?_) k
    · simpa using hU₁ i a
    · simpa using hU₂ i b
  · intro k j
    refine Fin.addCases (fun a => ?_) (fun b => ?_) k
    · simpa using hV₁ a j
    · simpa using hV₂ b j
  · ext i j
    simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.of_apply, Fin.sum_univ_add,
      Fin.addCases_left, Fin.addCases_right]

theorem hasNonnegFact_smul {M : Matrix ι κ K} {r : ℕ} {c : K} (hc : 0 ≤ c)
    (hM : HasNonnegFact M r) : HasNonnegFact (c • M) r := by
  rcases hM with ⟨U, V, hU, hV, rfl⟩
  exact ⟨c • U, V, isNonneg_smul hc hU, hV, Matrix.smul_mul c U V⟩

/-- The **nonnegative rank** of a matrix `M : Matrix ι κ K` is the least `r : ℕ` such that `M`
admits a nonnegative factorization `M = U * V` of inner dimension `r`. -/
noncomputable def nonnegRank (M : Matrix ι κ K) : ℕ :=
  sInf {r : ℕ | HasNonnegFact M r}

omit [IsStrictOrderedRing K] in
theorem nonnegRank_le {M : Matrix ι κ K} {r : ℕ} (h : HasNonnegFact M r) :
    nonnegRank M ≤ r :=
  Nat.sInf_le h

omit [IsStrictOrderedRing K] in
theorem hasNonnegFact_nonnegRank {M : Matrix ι κ K} (h : ∃ r, HasNonnegFact M r) :
    HasNonnegFact M (nonnegRank M) :=
  Nat.sInf_mem h

theorem hasNonnegFact_nonnegRank_of_isNonneg [Fintype ι] {M : Matrix ι κ K} (hM : IsNonneg M) :
    HasNonnegFact M (nonnegRank M) :=
  hasNonnegFact_nonnegRank ⟨Fintype.card ι, hasNonnegFact_card_rows hM⟩

theorem nonnegRank_le_iff [Fintype ι] {M : Matrix ι κ K} (hM : IsNonneg M) {r : ℕ} :
    nonnegRank M ≤ r ↔ HasNonnegFact M r :=
  ⟨fun hr => hasNonnegFact_mono (hasNonnegFact_nonnegRank_of_isNonneg hM) hr, nonnegRank_le⟩

omit [IsStrictOrderedRing K] in
theorem le_nonnegRank {M : Matrix ι κ K} {n : ℕ} (hEx : ∃ r, HasNonnegFact M r)
    (h : ∀ r, HasNonnegFact M r → n ≤ r) : n ≤ nonnegRank M :=
  le_csInf hEx h

omit [IsStrictOrderedRing K] in
theorem nonnegRank_zero : nonnegRank (0 : Matrix ι κ K) = 0 :=
  Nat.eq_zero_of_le_zero (nonnegRank_le hasNonnegFact_zero)

theorem nonnegRank_eq_zero_iff [Fintype ι] {M : Matrix ι κ K} (hM : IsNonneg M) :
    nonnegRank M = 0 ↔ M = 0 := by
  constructor
  · intro h0
    have hfact := hasNonnegFact_nonnegRank_of_isNonneg hM
    rw [h0] at hfact
    rcases hfact with ⟨U, V, _, _, rfl⟩
    ext i j
    simp [Matrix.mul_apply]
  · rintro rfl
    exact nonnegRank_zero

theorem nonnegRank_le_card_rows [Fintype ι] {M : Matrix ι κ K} (hM : IsNonneg M) :
    nonnegRank M ≤ Fintype.card ι :=
  nonnegRank_le (hasNonnegFact_card_rows hM)

theorem nonnegRank_le_card_cols [Fintype κ] {M : Matrix ι κ K} (hM : IsNonneg M) :
    nonnegRank M ≤ Fintype.card κ :=
  nonnegRank_le (hasNonnegFact_card_cols hM)

omit [IsStrictOrderedRing K] in
theorem nonnegRank_transpose (M : Matrix ι κ K) : nonnegRank Mᵀ = nonnegRank M := by
  unfold nonnegRank
  congr 1
  ext r
  exact hasNonnegFact_transpose_iff

omit [IsStrictOrderedRing K] in
theorem nonnegRank_submatrix_le {M : Matrix ι κ K} (f : ι' → ι) (g : κ' → κ)
    (hEx : ∃ r, HasNonnegFact M r) : nonnegRank (M.submatrix f g) ≤ nonnegRank M :=
  nonnegRank_le (hasNonnegFact_submatrix (hasNonnegFact_nonnegRank hEx) f g)

theorem nonnegRank_submatrix_le_of_isNonneg [Fintype ι] {M : Matrix ι κ K} (hM : IsNonneg M)
    (f : ι' → ι) (g : κ' → κ) : nonnegRank (M.submatrix f g) ≤ nonnegRank M :=
  nonnegRank_submatrix_le f g ⟨Fintype.card ι, hasNonnegFact_card_rows hM⟩

omit [IsStrictOrderedRing K] in
theorem nonnegRank_add_le {M N : Matrix ι κ K}
    (hM : ∃ r, HasNonnegFact M r) (hN : ∃ s, HasNonnegFact N s) :
    nonnegRank (M + N) ≤ nonnegRank M + nonnegRank N :=
  nonnegRank_le (hasNonnegFact_add (hasNonnegFact_nonnegRank hM) (hasNonnegFact_nonnegRank hN))

end NonnegRank

/-! ### Part 2: Polytope Slack Matrices & Yannakakis's (1988/1991) Factorization Theorem -/

section Yannakakis

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {d : ℕ} {ι κ : Type*}

/-- The **slack matrix** of a polytope with facet inequalities `A x ≤ b` and vertices `v`:
entry `(i, j)` is the slack `b j - (A *ᵥ v i) j` of vertex `v i` with respect to facet `j`. -/
def slackMatrix (A : Matrix κ (Fin d) K) (b : κ → K) (v : ι → Fin d → K) : Matrix ι κ K :=
  Matrix.of fun i j => b j - (A *ᵥ v i) j

omit [LinearOrder K] [IsStrictOrderedRing K] in
@[simp]
theorem slackMatrix_apply (A : Matrix κ (Fin d) K) (b : κ → K) (v : ι → Fin d → K) (i : ι)
    (j : κ) : slackMatrix A b v i j = b j - ∑ t : Fin d, A j t * v i t := by
  simp [slackMatrix, Matrix.mulVec, dotProduct]

theorem isNonneg_slackMatrix {A : Matrix κ (Fin d) K} {b : κ → K} {v : ι → Fin d → K}
    (hv : ∀ i j, (A *ᵥ v i) j ≤ b j) : IsNonneg (slackMatrix A b v) :=
  fun i j => sub_nonneg.mpr (hv i j)

/-- A linear **extended formulation** of size `r` for the polytope `(A, b, v)` consists of:
- `numAux` auxiliary variables `y : Fin numAux → K`,
- `numEq` linear equality constraints `C x + D y = g`,
- `r` linear inequality constraints `E x + F y ≤ h`,
- a feasible lift `vertexLift i` for every vertex `v i`, and
- for every facet inequality `A j · x ≤ b j`, dual multipliers `(dualEq j, dualIneq j)` with
  `dualIneq j ≥ 0` certifying that `A j · x ≤ b j` is a nonnegative linear consequence of the
  lifted linear system. -/
structure ExtendedFormulation (A : Matrix κ (Fin d) K) (b : κ → K) (v : ι → Fin d → K)
    (r : ℕ) where
  numAux : ℕ
  numEq : ℕ
  C : Matrix (Fin numEq) (Fin d) K
  D : Matrix (Fin numEq) (Fin numAux) K
  g : Fin numEq → K
  E : Matrix (Fin r) (Fin d) K
  F : Matrix (Fin r) (Fin numAux) K
  h : Fin r → K
  vertexLift : ι → Fin numAux → K
  vertexLift_eq : ∀ i, C *ᵥ v i + D *ᵥ vertexLift i = g
  vertexLift_le : ∀ i k, (E *ᵥ v i + F *ᵥ vertexLift i) k ≤ h k
  dualEq : κ → Fin numEq → K
  dualIneq : κ → Fin r → K
  dualIneq_nonneg : ∀ j k, 0 ≤ dualIneq j k
  dual_x : ∀ j, Cᵀ *ᵥ dualEq j + Eᵀ *ᵥ dualIneq j = A j
  dual_y : ∀ j, Dᵀ *ᵥ dualEq j + Fᵀ *ᵥ dualIneq j = 0
  dual_rhs : ∀ j, dotProduct (dualEq j) g + dotProduct (dualIneq j) h = b j

namespace ExtendedFormulation

variable {A : Matrix κ (Fin d) K} {b : κ → K} {v : ι → Fin d → K} {r : ℕ}

/-- A point `(x, y)` is feasible in the lifted polyhedron of `ef` if it satisfies all equalities
`C x + D y = g` and all `r` inequalities `E x + F y ≤ h`. -/
def Feasible (ef : ExtendedFormulation A b v r) (x : Fin d → K) (y : Fin ef.numAux → K) : Prop :=
  ef.C *ᵥ x + ef.D *ᵥ y = ef.g ∧ ∀ k, (ef.E *ᵥ x + ef.F *ᵥ y) k ≤ ef.h k

omit [IsStrictOrderedRing K] in
/-- Every vertex `v i` lifts to a feasible point `(v i, ef.vertexLift i)`. -/
theorem lifts_vertex (ef : ExtendedFormulation A b v r) (i : ι) :
    ef.Feasible (v i) (ef.vertexLift i) :=
  ⟨ef.vertexLift_eq i, ef.vertexLift_le i⟩

/-- Auxiliary algebraic identity: for any `(x, y)` satisfying the equality constraints
`C x + D y = g`, the slack `b j - (A *ᵥ x) j` equals the nonnegative-weighted sum of the
inequality slacks `h k - (E x + F y) k`. -/
theorem slack_eq_dual_dot (ef : ExtendedFormulation A b v r) {x : Fin d → K}
    {y : Fin ef.numAux → K} (heq : ef.C *ᵥ x + ef.D *ᵥ y = ef.g) (j : κ) :
    b j - (A *ᵥ x) j =
      ∑ k : Fin r, (ef.h k - (ef.E *ᵥ x + ef.F *ᵥ y) k) * ef.dualIneq j k := by
  have h1 : dotProduct (ef.dualEq j) (ef.g - (ef.C *ᵥ x + ef.D *ᵥ y)) = 0 := by
    rw [heq, sub_self, dotProduct_zero]
  have h2 :
      ∑ k : Fin r, (ef.h k - (ef.E *ᵥ x + ef.F *ᵥ y) k) * ef.dualIneq j k =
        dotProduct (ef.dualIneq j) (ef.h - (ef.E *ᵥ x + ef.F *ᵥ y)) := by
    simp only [dotProduct]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [mul_comm]
  rw [h2]
  have h3 :
      dotProduct (ef.dualIneq j) (ef.h - (ef.E *ᵥ x + ef.F *ᵥ y)) =
        dotProduct (ef.dualEq j) (ef.g - (ef.C *ᵥ x + ef.D *ᵥ y)) +
          dotProduct (ef.dualIneq j) (ef.h - (ef.E *ᵥ x + ef.F *ᵥ y)) := by
    rw [h1, zero_add]
  rw [h3]
  have hEq :
      dotProduct (ef.dualEq j) (ef.g - (ef.C *ᵥ x + ef.D *ᵥ y)) =
        dotProduct (ef.dualEq j) ef.g - dotProduct (ef.Cᵀ *ᵥ ef.dualEq j) x -
          dotProduct (ef.Dᵀ *ᵥ ef.dualEq j) y := by
    rw [dotProduct_sub, dotProduct_add, dotProduct_mulVec, dotProduct_mulVec,
      ← mulVec_transpose, ← mulVec_transpose, sub_add_eq_sub_sub]
  have hIn :
      dotProduct (ef.dualIneq j) (ef.h - (ef.E *ᵥ x + ef.F *ᵥ y)) =
        dotProduct (ef.dualIneq j) ef.h - dotProduct (ef.Eᵀ *ᵥ ef.dualIneq j) x -
          dotProduct (ef.Fᵀ *ᵥ ef.dualIneq j) y := by
    rw [dotProduct_sub, dotProduct_add, dotProduct_mulVec, dotProduct_mulVec,
      ← mulVec_transpose, ← mulVec_transpose, sub_add_eq_sub_sub]
  rw [hEq, hIn]
  have hAx : (A *ᵥ x) j = dotProduct (ef.Cᵀ *ᵥ ef.dualEq j) x +
      dotProduct (ef.Eᵀ *ᵥ ef.dualIneq j) x := by
    rw [← add_dotProduct, ef.dual_x j]
    rfl
  have h0y : dotProduct (ef.Dᵀ *ᵥ ef.dualEq j) y + dotProduct (ef.Fᵀ *ᵥ ef.dualIneq j) y = 0 := by
    rw [← add_dotProduct, ef.dual_y j, zero_dotProduct]
  rw [← ef.dual_rhs j, hAx]
  linarith

/-- **Projection soundness**: every feasible point `(x, y)` of the extended formulation projects
to a point `x` satisfying all facet inequalities `A x ≤ b`. -/
theorem projection_valid (ef : ExtendedFormulation A b v r) {x : Fin d → K}
    {y : Fin ef.numAux → K} (hf : ef.Feasible x y) : ∀ j, (A *ᵥ x) j ≤ b j := by
  intro j
  rw [← sub_nonneg, ef.slack_eq_dual_dot hf.1 j]
  exact Finset.sum_nonneg fun k _ =>
    mul_nonneg (sub_nonneg.mpr (hf.2 k)) (ef.dualIneq_nonneg j k)

/-- **Convex-hull lifting**: every convex combination of vertices `v i` lifts to a feasible point
in the extended formulation. -/
theorem lifts_convexComb [Fintype ι] (ef : ExtendedFormulation A b v r) (w : ι → K)
    (hw_nonneg : ∀ i, 0 ≤ w i) (hw_sum : ∑ i : ι, w i = 1) :
    ef.Feasible (∑ i : ι, w i • v i) (∑ i : ι, w i • ef.vertexLift i) := by
  constructor
  · ext q
    have hmul :
        (ef.C *ᵥ ∑ i : ι, w i • v i + ef.D *ᵥ ∑ i : ι, w i • ef.vertexLift i) q =
          ∑ i : ι, w i * (ef.C *ᵥ v i + ef.D *ᵥ ef.vertexLift i) q := by
      simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, mul_add, Finset.mul_sum, Finset.sum_add_distrib]
      congr 1 <;>
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun i _ => ?_
        ring
    rw [hmul]
    calc
      ∑ i : ι, w i * (ef.C *ᵥ v i + ef.D *ᵥ ef.vertexLift i) q
        = ∑ i : ι, w i * ef.g q := by
            refine Finset.sum_congr rfl fun i _ => by rw [ef.vertexLift_eq i]
      _ = (∑ i : ι, w i) * ef.g q := by rw [Finset.sum_mul]
      _ = ef.g q := by rw [hw_sum, one_mul]
  · intro k
    have hmul :
        (ef.E *ᵥ ∑ i : ι, w i • v i + ef.F *ᵥ ∑ i : ι, w i • ef.vertexLift i) k =
          ∑ i : ι, w i * (ef.E *ᵥ v i + ef.F *ᵥ ef.vertexLift i) k := by
      simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, mul_add, Finset.mul_sum, Finset.sum_add_distrib]
      congr 1 <;>
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun i _ => ?_
        ring
    rw [hmul]
    calc
      ∑ i : ι, w i * (ef.E *ᵥ v i + ef.F *ᵥ ef.vertexLift i) k
        ≤ ∑ i : ι, w i * ef.h k :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ef.vertexLift_le i k) (hw_nonneg i)
      _ = (∑ i : ι, w i) * ef.h k := by rw [Finset.sum_mul]
      _ = ef.h k := by rw [hw_sum, one_mul]

/-- Convenience constructor for a pure-inequality extended formulation `E x + F y ≤ h` (with no
equality constraints, `numEq = 0`). -/
def ofInequalities (numAux : ℕ)
    (E : Matrix (Fin r) (Fin d) K) (F : Matrix (Fin r) (Fin numAux) K) (h : Fin r → K)
    (vertexLift : ι → Fin numAux → K)
    (vertexLift_le : ∀ i k, (E *ᵥ v i + F *ᵥ vertexLift i) k ≤ h k)
    (dualIneq : κ → Fin r → K)
    (dualIneq_nonneg : ∀ j k, 0 ≤ dualIneq j k)
    (dual_x : ∀ j, Eᵀ *ᵥ dualIneq j = A j)
    (dual_y : ∀ j, Fᵀ *ᵥ dualIneq j = 0)
    (dual_rhs : ∀ j, dotProduct (dualIneq j) h = b j) :
    ExtendedFormulation A b v r where
  numAux := numAux
  numEq := 0
  C := 0
  D := 0
  g := 0
  E := E
  F := F
  h := h
  vertexLift := vertexLift
  vertexLift_eq := fun _ => by ext q; exact Fin.elim0 q
  vertexLift_le := vertexLift_le
  dualEq := fun _ => 0
  dualIneq := dualIneq
  dualIneq_nonneg := dualIneq_nonneg
  dual_x := fun j => by simpa using dual_x j
  dual_y := fun j => by simpa using dual_y j
  dual_rhs := fun j => by simpa using dual_rhs j

end ExtendedFormulation

/-- Predicate stating that `(A, b, v)` admits an extended formulation of size `r`. -/
def HasExtendedFormulation (A : Matrix κ (Fin d) K) (b : κ → K) (v : ι → Fin d → K)
    (r : ℕ) : Prop :=
  Nonempty (ExtendedFormulation A b v r)

/-- The **extension complexity** of `(A, b, v)` is the minimum number of linear inequalities `r`
in any extended formulation of `(A, b, v)`. -/
noncomputable def extensionComplexity (A : Matrix κ (Fin d) K) (b : κ → K)
    (v : ι → Fin d → K) : ℕ :=
  sInf {r : ℕ | HasExtendedFormulation A b v r}

/-- **Yannakakis's Factorization Theorem (Forward Direction)**:
Every extended formulation of size `r` produces a nonnegative factorization of the slack matrix
of inner dimension `r`. -/
theorem yannakakis_forward {A : Matrix κ (Fin d) K} {b : κ → K} {v : ι → Fin d → K} {r : ℕ}
    (hef : HasExtendedFormulation A b v r) : HasNonnegFact (slackMatrix A b v) r := by
  rcases hef with ⟨ef⟩
  refine ⟨Matrix.of fun i k => ef.h k - (ef.E *ᵥ v i + ef.F *ᵥ ef.vertexLift i) k,
    Matrix.of fun k j => ef.dualIneq j k, ?_, ?_, ?_⟩
  · intro i k
    exact sub_nonneg.mpr (ef.vertexLift_le i k)
  · intro k j
    exact ef.dualIneq_nonneg j k
  · ext i j
    rw [Matrix.mul_apply, slackMatrix, Matrix.of_apply]
    simp only [Matrix.of_apply]
    exact (ef.slack_eq_dual_dot (ef.vertexLift_eq i) j).symm

theorem nonnegRank_slackMatrix_le_of_ef {A : Matrix κ (Fin d) K} {b : κ → K} {v : ι → Fin d → K}
    {r : ℕ} (hef : HasExtendedFormulation A b v r) : nonnegRank (slackMatrix A b v) ≤ r :=
  nonnegRank_le (yannakakis_forward hef)

/-- **Yannakakis's Factorization Theorem (Converse Direction)**:
Given any nonnegative factorization `U * V = slackMatrix A b v` of inner dimension `r`, the
lifted system `{(x, y) | A x + Vᵀ y = b, -y ≤ 0}` is an explicit extended formulation of size `r`.
-/
theorem yannakakis_converse [Fintype κ] {A : Matrix κ (Fin d) K} {b : κ → K}
    {v : ι → Fin d → K} {r : ℕ} (hfact : HasNonnegFact (slackMatrix A b v) r) :
    HasExtendedFormulation A b v r := by
  rcases hfact with ⟨U, V, hU, hV, hUV⟩
  let e : κ ≃ Fin (Fintype.card κ) := Fintype.equivFin κ
  refine ⟨{
    numAux := r
    numEq := Fintype.card κ
    C := Matrix.of fun q t => A (e.symm q) t
    D := Matrix.of fun q k => V k (e.symm q)
    g := fun q => b (e.symm q)
    E := 0
    F := -(1 : Matrix (Fin r) (Fin r) K)
    h := 0
    vertexLift := fun i => U i
    vertexLift_eq := ?_
    vertexLift_le := ?_
    dualEq := fun j => Pi.single (e j) (1 : K)
    dualIneq := fun j k => V k j
    dualIneq_nonneg := fun j k => hV k j
    dual_x := ?_
    dual_y := ?_
    dual_rhs := ?_
  }⟩
  · intro i
    ext q
    have hEntry := congr_fun (congr_fun hUV i) (e.symm q)
    simp only [Matrix.mul_apply, slackMatrix, Matrix.of_apply, Matrix.mulVec, dotProduct] at hEntry
    have hcomm : ∑ k : Fin r, V k (e.symm q) * U i k = ∑ k : Fin r, U i k * V k (e.symm q) :=
      Finset.sum_congr rfl fun _ _ => mul_comm _ _
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.of_apply]
    rw [hcomm, hEntry]
    ring
  · intro i k
    simp only [Pi.add_apply, zero_mulVec, Pi.zero_apply, zero_add, neg_mulVec, one_mulVec,
      Pi.neg_apply, neg_nonpos]
    exact hU i k
  · intro j
    ext t
    simp only [Pi.add_apply, transpose_zero, zero_mulVec, Pi.zero_apply, add_zero, Matrix.mulVec,
      dotProduct, transpose_apply, Matrix.of_apply, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Equiv.symm_apply_apply]
  · intro j
    ext k
    simp only [Pi.add_apply, transpose_neg, transpose_one, neg_mulVec, one_mulVec, Pi.neg_apply,
      Matrix.mulVec, dotProduct, transpose_apply, Matrix.of_apply, Pi.single_apply, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Equiv.symm_apply_apply,
      Pi.zero_apply, add_neg_cancel]
  · intro j
    simp only [dotProduct, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, Equiv.symm_apply_apply, Pi.zero_apply, mul_zero,
      Finset.sum_const_zero, add_zero]

/-- **Yannakakis's Factorization Theorem (1988/1991)**:
A finite-facet polytope `(A, b, v)` admits an extended formulation of size `r` if and only if
its slack matrix admits a nonnegative factorization of inner dimension `r`. -/
theorem yannakakis_factorization_iff [Fintype κ] {A : Matrix κ (Fin d) K} {b : κ → K}
    {v : ι → Fin d → K} {r : ℕ} :
    HasExtendedFormulation A b v r ↔ HasNonnegFact (slackMatrix A b v) r :=
  ⟨yannakakis_forward, yannakakis_converse⟩

/-- **Yannakakis's Extension Complexity Theorem**:
The extension complexity of a finite-facet polytope equals the nonnegative rank of its slack
matrix. -/
theorem extensionComplexity_eq_nonnegRank [Fintype κ] (A : Matrix κ (Fin d) K) (b : κ → K)
    (v : ι → Fin d → K) :
    extensionComplexity A b v = nonnegRank (slackMatrix A b v) := by
  unfold extensionComplexity nonnegRank
  congr 1
  ext r
  exact yannakakis_factorization_iff

end Yannakakis

/-! ### Part 3: Three Lower-Bound Engines for Nonnegative Rank -/

section LowerBoundEngines

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {ι κ : Type*}

/-! #### Engine 1: Linear-Algebraic Rank Lower Bound -/

omit [IsStrictOrderedRing K] in
theorem matrix_rank_le_of_hasNonnegFact [Fintype κ] {M : Matrix ι κ K} {r : ℕ}
    (h : HasNonnegFact M r) : M.rank ≤ r := by
  rcases h with ⟨U, V, _, _, rfl⟩
  exact (Matrix.rank_mul_le_left U V).trans
    ((Matrix.rank_le_card_width U).trans (Fintype.card_fin r).le)

omit [IsStrictOrderedRing K] in
/-- The ordinary linear-algebraic rank of `M` lower-bounds its nonnegative rank. -/
theorem matrix_rank_le_nonnegRank [Fintype κ] {M : Matrix ι κ K}
    (hEx : ∃ r, HasNonnegFact M r) : M.rank ≤ nonnegRank M :=
  matrix_rank_le_of_hasNonnegFact (hasNonnegFact_nonnegRank hEx)

theorem matrix_rank_le_nonnegRank_of_isNonneg [Fintype κ] {M : Matrix ι κ K} (hM : IsNonneg M) :
    M.rank ≤ nonnegRank M :=
  matrix_rank_le_nonnegRank ⟨Fintype.card κ, hasNonnegFact_card_cols hM⟩

theorem matrix_rank_le_extensionComplexity [Fintype κ] {d : ℕ} {A : Matrix κ (Fin d) K}
    {b : κ → K} {v : ι → Fin d → K} (hv : ∀ i j, (A *ᵥ v i) j ≤ b j) :
    (slackMatrix A b v).rank ≤ extensionComplexity A b v := by
  rw [extensionComplexity_eq_nonnegRank]
  exact matrix_rank_le_nonnegRank_of_isNonneg (isNonneg_slackMatrix hv)

/-! #### Engine 2: Combinatorial Rectangle Cover Lower Bound -/

/-- A **rectangle cover** of size `r` for the positive support `{(i, j) | 0 < M i j}` of `M`
consists of `r` combinatorial rectangles `R k × C k` contained in the positive support whose
union covers the entire positive support. -/
def HasRectangleCover (M : Matrix ι κ K) (r : ℕ) : Prop :=
  ∃ (R : Fin r → Set ι) (C : Fin r → Set κ),
    (∀ k, ∀ i ∈ R k, ∀ j ∈ C k, 0 < M i j) ∧
    (∀ i j, 0 < M i j → ∃ k, i ∈ R k ∧ j ∈ C k)

/-- The **rectangle covering number** (Boolean support rank) of `M`. -/
noncomputable def rectangleCoverNumber (M : Matrix ι κ K) : ℕ :=
  sInf {r : ℕ | HasRectangleCover M r}

/-- Every nonnegative factorization of inner dimension `r` induces a support rectangle cover of
size `r` via `R k = {i | 0 < U i k}` and `C k = {j | 0 < V k j}`. -/
theorem hasRectangleCover_of_hasNonnegFact {M : Matrix ι κ K} {r : ℕ}
    (h : HasNonnegFact M r) : HasRectangleCover M r := by
  rcases h with ⟨U, V, hU, hV, rfl⟩
  refine ⟨fun k => {i | 0 < U i k}, fun k => {j | 0 < V k j}, ?_, ?_⟩
  · intro k i hi j hj
    rw [Matrix.mul_apply]
    have hpos : 0 < U i k * V k j := mul_pos hi hj
    have hle : U i k * V k j ≤ ∑ l : Fin r, U i l * V l j :=
      Finset.single_le_sum (fun l _ => mul_nonneg (hU i l) (hV l j)) (Finset.mem_univ k)
    exact lt_of_lt_of_le hpos hle
  · intro i j hij
    by_contra hnone
    push Not at hnone
    have hzero : (U * V) i j = 0 := by
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun k _ => ?_
      have hk := hnone k
      rcases eq_or_lt_of_le (hU i k) with hUk | hUk
      · simp [← hUk]
      · have hVk : V k j = 0 := le_antisymm (not_lt.mp (hk hUk)) (hV k j)
        simp [hVk]
    exact ne_of_gt hij hzero

/-- The rectangle covering number of `M` lower-bounds its nonnegative rank. -/
theorem rectangleCoverNumber_le_nonnegRank {M : Matrix ι κ K}
    (hEx : ∃ r, HasNonnegFact M r) : rectangleCoverNumber M ≤ nonnegRank M :=
  Nat.sInf_le (hasRectangleCover_of_hasNonnegFact (hasNonnegFact_nonnegRank hEx))

/-! #### Engine 3: Fooling Set Lower Bound -/

/-- A finite set `S : Finset (ι × κ)` is a **fooling set** for the support of `M` if every
entry in `S` is strictly positive, and for any two distinct pairs `p, q ∈ S`, at least one of
the cross-entries `M p.1 q.2` or `M q.1 p.2` is `0`. -/
def IsFoolingSet (M : Matrix ι κ K) (S : Finset (ι × κ)) : Prop :=
  (∀ p ∈ S, 0 < M p.1 p.2) ∧
  (∀ p ∈ S, ∀ q ∈ S, p ≠ q → M p.1 q.2 = 0 ∨ M q.1 p.2 = 0)

omit [IsStrictOrderedRing K] in
theorem foolingSet_card_le_of_hasRectangleCover {M : Matrix ι κ K} {S : Finset (ι × κ)} {r : ℕ}
    (hS : IsFoolingSet M S) (hcov : HasRectangleCover M r) : S.card ≤ r := by
  rcases hcov with ⟨R, C, hRect, hCover⟩
  rcases Nat.eq_zero_or_pos r with rfl | hrpos
  · have hEmpty : S = ∅ := by
      ext p
      simp only [Finset.notMem_empty, iff_false]
      intro hp
      rcases hCover p.1 p.2 (hS.1 p hp) with ⟨k, _, _⟩
      exact Fin.elim0 k
    simp [hEmpty]
  · classical
    have hEx : ∀ p ∈ S, ∃ k : Fin r, p.1 ∈ R k ∧ p.2 ∈ C k :=
      fun p hp => hCover p.1 p.2 (hS.1 p hp)
    let f : ι × κ → Fin r := fun p =>
      if hp : p ∈ S then Classical.choose (hEx p hp) else ⟨0, hrpos⟩
    have hf_mem : ∀ p (hp : p ∈ S), p.1 ∈ R (f p) ∧ p.2 ∈ C (f p) := by
      intro p hp
      simpa [f, hp] using Classical.choose_spec (hEx p hp)
    have hinj : Set.InjOn f S := by
      intro p hp q hq hpq
      by_contra hne
      have hpR := (hf_mem p hp).1
      have hpC := (hf_mem p hp).2
      have hqR := (hf_mem q hq).1
      have hqC := (hf_mem q hq).2
      rw [← hpq] at hqR hqC
      rcases hS.2 p hp q hq hne with hzero | hzero
      · exact ne_of_gt (hRect (f p) p.1 hpR q.2 hqC) hzero
      · exact ne_of_gt (hRect (f p) q.1 hqR p.2 hpC) hzero
    calc
      S.card ≤ (Finset.univ : Finset (Fin r)).card :=
        Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) hinj
      _ = r := Finset.card_fin r

omit [IsStrictOrderedRing K] in
theorem foolingSet_card_le_rectangleCoverNumber {M : Matrix ι κ K} {S : Finset (ι × κ)}
    (hS : IsFoolingSet M S) (hEx : ∃ r, HasRectangleCover M r) :
    S.card ≤ rectangleCoverNumber M :=
  foolingSet_card_le_of_hasRectangleCover hS (Nat.sInf_mem hEx)

theorem foolingSet_card_le_of_hasNonnegFact {M : Matrix ι κ K} {S : Finset (ι × κ)} {r : ℕ}
    (hS : IsFoolingSet M S) (hfact : HasNonnegFact M r) : S.card ≤ r :=
  foolingSet_card_le_of_hasRectangleCover hS (hasRectangleCover_of_hasNonnegFact hfact)

/-- Every fooling set `S` for the support of `M` gives a lower bound `S.card ≤ nonnegRank M`. -/
theorem foolingSet_card_le_nonnegRank {M : Matrix ι κ K} {S : Finset (ι × κ)}
    (hS : IsFoolingSet M S) (hEx : ∃ r, HasNonnegFact M r) : S.card ≤ nonnegRank M :=
  foolingSet_card_le_of_hasNonnegFact hS (hasNonnegFact_nonnegRank hEx)

/-- **Fooling-set lower bound for extended formulations**: if a submatrix of `slackMatrix A b v`
contains a fooling set of cardinality `s`, then every extended formulation of `(A, b, v)` has
size at least `s`. -/
theorem foolingSet_card_le_of_ef_submatrix {d : ℕ} {ι' κ' : Type*}
    {A : Matrix κ (Fin d) K} {b : κ → K} {v : ι → Fin d → K} {r : ℕ}
    (f : ι' → ι) (g : κ' → κ) {S : Finset (ι' × κ')}
    (hS : IsFoolingSet ((slackMatrix A b v).submatrix f g) S)
    (hef : HasExtendedFormulation A b v r) : S.card ≤ r :=
  foolingSet_card_le_of_hasNonnegFact hS (hasNonnegFact_submatrix (yannakakis_forward hef) f g)

theorem foolingSet_card_le_extensionComplexity [Fintype κ] {d : ℕ} {ι' κ' : Type*}
    {A : Matrix κ (Fin d) K} {b : κ → K} {v : ι → Fin d → K}
    (hv : ∀ i j, (A *ᵥ v i) j ≤ b j) (f : ι' → ι) (g : κ' → κ) {S : Finset (ι' × κ')}
    (hS : IsFoolingSet ((slackMatrix A b v).submatrix f g) S) :
    S.card ≤ extensionComplexity A b v := by
  rw [extensionComplexity_eq_nonnegRank]
  have hEx : ∃ r, HasNonnegFact (slackMatrix A b v) r :=
    ⟨Fintype.card κ, hasNonnegFact_card_cols (isNonneg_slackMatrix hv)⟩
  exact (foolingSet_card_le_nonnegRank hS
    ⟨Fintype.card κ, hasNonnegFact_submatrix
      (hasNonnegFact_card_cols (isNonneg_slackMatrix hv)) f g⟩).trans
    (nonnegRank_submatrix_le f g hEx)

end LowerBoundEngines

/-! ### Part 4: Concrete Exponential Nonnegative Rank & Extended Formulation Lower Bounds -/

section ConcreteBounds

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-! #### 4.1 Identity Matrix -/

/-- The nonnegative rank of the `m × m` identity matrix is exactly `m`. -/
theorem nonnegRank_one (m : ℕ) : nonnegRank (1 : Matrix (Fin m) (Fin m) K) = m := by
  apply le_antisymm
  · exact (nonnegRank_le_card_rows (isNonneg_one (K := K) (ι := Fin m))).trans
      (Fintype.card_fin m).le
  · calc
      m = (1 : Matrix (Fin m) (Fin m) K).rank := by simp [Matrix.rank_one]
      _ ≤ nonnegRank (1 : Matrix (Fin m) (Fin m) K) :=
        matrix_rank_le_nonnegRank_of_isNonneg (isNonneg_one (K := K) (ι := Fin m))

/-! #### 4.2 The Disjointness Matrix `DISJ_n` -/

/-- The `2^n × 2^n` **disjointness matrix** over `K`: entry `(x, y)` is `1` if `x` and `y`
represent disjoint subsets of `Fin n`, and `0` otherwise. -/
def disjMatrix (K : Type*) [Zero K] [One K] (n : ℕ) :
    Matrix (Fin n → Bool) (Fin n → Bool) K :=
  Matrix.of fun x y => if ∀ i : Fin n, !(x i && y i) then 1 else 0

theorem isNonneg_disjMatrix (n : ℕ) : IsNonneg (disjMatrix K n) := by
  intro x y
  simp only [disjMatrix, Matrix.of_apply]
  split_ifs <;> simp

/-- The anti-diagonal `{(x, !x) | x : Fin n → Bool}` is a fooling set of size `2^n` for
`disjMatrix K n`. -/
def disjFoolingSet (n : ℕ) : Finset ((Fin n → Bool) × (Fin n → Bool)) :=
  Finset.univ.image fun x : Fin n → Bool => (x, fun i => !x i)

theorem disjFoolingSet_card (n : ℕ) : (disjFoolingSet n).card = 2 ^ n := by
  unfold disjFoolingSet
  rw [Finset.card_image_of_injective]
  · simp [Fintype.card_pi]
  · intro x y hxy
    exact congr_arg Prod.fst hxy

theorem isFoolingSet_disjMatrix (n : ℕ) :
    IsFoolingSet (disjMatrix K n) (disjFoolingSet n) := by
  constructor
  · intro p hp
    rcases Finset.mem_image.mp hp with ⟨x, _, rfl⟩
    simp [disjMatrix]
  · intro p hp q hq hne
    rcases Finset.mem_image.mp hp with ⟨x, _, rfl⟩
    rcases Finset.mem_image.mp hq with ⟨y, _, rfl⟩
    have hxy : x ≠ y := fun h => hne (by subst h; rfl)
    have hex : ∃ i : Fin n, x i ≠ y i := by
      by_contra hall
      push Not at hall
      exact hxy (funext hall)
    rcases hex with ⟨i, hi⟩
    cases hx : x i <;> cases hy : y i
    · exact absurd (hx.trans hy.symm) hi
    · right
      simp only [disjMatrix, Matrix.of_apply]
      rw [if_neg]
      intro hall
      have := hall i
      simp [hx, hy] at this
    · left
      simp only [disjMatrix, Matrix.of_apply]
      rw [if_neg]
      intro hall
      have := hall i
      simp [hx, hy] at this
    · exact absurd (hx.trans hy.symm) hi

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- `disjMatrix K n` has full linear-algebraic rank `2^n`, proved by strong induction on Hamming
weight (subset cardinality). -/
theorem rank_disjMatrix_eq (n : ℕ) : (disjMatrix K n).rank = 2 ^ n := by
  have hinj : Function.Injective (disjMatrix K n).mulVecLin := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hv' : ∀ x : Fin n → Bool, ∑ y : Fin n → Bool, disjMatrix K n x y * v y = 0 := by
      intro x
      have := congr_fun hv x
      simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] using this
    suffices hwt : ∀ k : ℕ, ∀ z : Fin n → Bool,
        (Finset.univ.filter fun i : Fin n => z i = true).card = k → v z = 0 by
      ext z
      exact hwt _ z rfl
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro z hz
      have hsum := hv' (fun i => !z i)
      have hsub : ∀ y : Fin n → Bool,
          (∀ i : Fin n, !(!z i && y i)) ↔ ∀ i : Fin n, y i = true → z i = true := by
        intro y
        constructor
        · intro h i hyi
          have := h i
          cases hzi : z i <;> simp [hzi, hyi] at this ⊢
        · intro h i
          cases hyi : y i
          · simp
          · simp [h i hyi]
      have hterm : ∀ y : Fin n → Bool, y ≠ z → disjMatrix K n (fun i => !z i) y * v y = 0 := by
        intro y hyz
        simp only [disjMatrix, Matrix.of_apply]
        split_ifs with hdisj
        · rw [one_mul]
          have hsub_yz : ∀ i : Fin n, y i = true → z i = true := (hsub y).mp hdisj
          have hssub : (Finset.univ.filter fun i : Fin n => y i = true) ⊂
              (Finset.univ.filter fun i : Fin n => z i = true) := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨fun i hi => ?_, ?_⟩
            · exact Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, hsub_yz i (Finset.mem_filter.mp hi).2⟩
            · intro heq
              apply hyz
              ext i
              have hi_iff : y i = true ↔ z i = true := by
                have := Finset.ext_iff.mp heq i
                simpa using this
              cases hyi : y i <;> cases hzi : z i <;> simp [hyi, hzi] at hi_iff ⊢
          have hlt : (Finset.univ.filter fun i : Fin n => y i = true).card < k := by
            rw [← hz]
            exact Finset.card_lt_card hssub
          exact ih _ hlt y rfl
        · exact zero_mul _
      have hsingle :
          ∑ y : Fin n → Bool, disjMatrix K n (fun i => !z i) y * v y =
            disjMatrix K n (fun i => !z i) z * v z :=
        Finset.sum_eq_single z (fun y _ hyz => hterm y hyz) (fun h => absurd (Finset.mem_univ z) h)
      rw [hsingle] at hsum
      have hdiag : disjMatrix K n (fun i => !z i) z = 1 := by
        simp [disjMatrix]
      rw [hdiag, one_mul] at hsum
      exact hsum
  rw [Matrix.rank, LinearMap.finrank_range_of_inj hinj, Module.finrank_pi]
  simp [Fintype.card_pi]

/-- The nonnegative rank of `disjMatrix K n` is **exactly `2^n`** (certified both by its size-`2^n`
fooling set and by its full linear-algebraic rank `2^n`). -/
theorem nonnegRank_disjMatrix_eq (n : ℕ) : nonnegRank (disjMatrix K n) = 2 ^ n := by
  apply le_antisymm
  · calc
      nonnegRank (disjMatrix K n) ≤ Fintype.card (Fin n → Bool) :=
        nonnegRank_le_card_rows (isNonneg_disjMatrix n)
      _ = 2 ^ n := by simp [Fintype.card_pi]
  · rw [← disjFoolingSet_card n]
    exact foolingSet_card_le_nonnegRank (isFoolingSet_disjMatrix n)
      ⟨Fintype.card (Fin n → Bool), hasNonnegFact_card_rows (isNonneg_disjMatrix n)⟩

/-! #### 4.3 The Correlation Polytope `COR(n)` & Squared-Disjointness Slack Matrix -/

/-- The `2^n × 2^n` **squared-disjointness / correlation-polytope slack matrix**
`M_{x, y} = (1 - ⟨x, y⟩)²` (Fiorini–Massar–Pokutta–Tiwary–de Wolf 2012). -/
def corrSlackMatrix (K : Type*) [Ring K] (n : ℕ) :
    Matrix (Fin n → Bool) (Fin n → Bool) K :=
  Matrix.of fun x y => (1 - ∑ i : Fin n, if x i && y i then (1 : K) else 0) ^ 2

theorem isNonneg_corrSlackMatrix (n : ℕ) : IsNonneg (corrSlackMatrix K n) :=
  fun _ _ => sq_nonneg _

/-- Vertices of the `n²`-dimensional correlation polytope `COR(n)`: `v_x = x xᵀ ∈ K^{n × n}`,
indexed in `Fin (n * n)` via `finProdFinEquiv`. -/
def corrVertex (K : Type*) [Zero K] [One K] (n : ℕ) (x : Fin n → Bool) : Fin (n * n) → K :=
  fun t =>
    let p := finProdFinEquiv.symm t
    if x p.1 && x p.2 then 1 else 0

/-- Facet normal matrix for the `2^n` valid Fiorini–Massar–Pokutta–Tiwary–de Wolf inequalities
`∑_i 2 y_i X_{ii} - ∑_{i, j} y_i y_j X_{ij} ≤ 1` on `COR(n)`. -/
def corrFacetA (K : Type*) [Ring K] (n : ℕ) : Matrix (Fin n → Bool) (Fin (n * n)) K :=
  Matrix.of fun y t =>
    let p := finProdFinEquiv.symm t
    (if p.1 = p.2 ∧ y p.1 then (2 : K) else 0) - (if y p.1 && y p.2 then 1 else 0)

/-- Right-hand side vector `b_y = 1` for the `COR(n)` facet inequalities. -/
def corrFacetB (K : Type*) [One K] (n : ℕ) : (Fin n → Bool) → K :=
  fun _ => 1

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The slack matrix of `(corrFacetA K n, corrFacetB K n, corrVertex K n)` is **identically**
`corrSlackMatrix K n`. -/
theorem slackMatrix_corrPolytope_eq (n : ℕ) :
    slackMatrix (corrFacetA K n) (corrFacetB K n) (corrVertex K n) = corrSlackMatrix K n := by
  ext x y
  rw [slackMatrix_apply, corrSlackMatrix, Matrix.of_apply, corrFacetB]
  set s : K := ∑ i : Fin n, if x i && y i then (1 : K) else 0
  have hsum :
      ∑ t : Fin (n * n), corrFacetA K n y t * corrVertex K n x t = 2 * s - s ^ 2 := by
    rw [← finProdFinEquiv.sum_comp]
    simp only [corrFacetA, corrVertex, Matrix.of_apply, Equiv.symm_apply_apply, sub_mul,
      Finset.sum_sub_distrib]
    have hdiag :
        ∑ p : Fin n × Fin n,
            (if p.1 = p.2 ∧ y p.1 then (2 : K) else 0) * (if x p.1 && x p.2 then 1 else 0) =
          2 * s := by
      rw [Fintype.sum_prod_type]
      simp only [s, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i]
      · cases x i <;> cases y i <;> simp
      · intro j _ hji
        have hne : i ≠ j := hji.symm
        simp [hne]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    have hquad :
        ∑ p : Fin n × Fin n,
            (if y p.1 && y p.2 then (1 : K) else 0) * (if x p.1 && x p.2 then 1 else 0) =
          s ^ 2 := by
      rw [Fintype.sum_prod_type, sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      cases x i <;> cases x j <;> cases y i <;> cases y j <;> simp
    rw [hdiag, hquad]
  rw [hsum]
  ring

theorem corrPolytope_valid (n : ℕ) (x y : Fin n → Bool) :
    (corrFacetA K n *ᵥ corrVertex K n x) y ≤ corrFacetB K n y := by
  have h := congr_fun (congr_fun (slackMatrix_corrPolytope_eq (K := K) n) x) y
  rw [slackMatrix, Matrix.of_apply] at h
  rw [← sub_nonneg, h]
  exact isNonneg_corrSlackMatrix n x y

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- **Polynomial real rank upper bound for `corrSlackMatrix K n`**:
despite having `2^n` rows and `2^n` columns, `corrSlackMatrix K n` has ordinary matrix rank
at most `n² + 1`, demonstrating why ordinary linear-algebraic rank cannot prove exponential
extension complexity lower bounds for `COR(n)`. -/
theorem rank_corrSlackMatrix_le (n : ℕ) : (corrSlackMatrix K n).rank ≤ n * n + 1 := by
  let U : Matrix (Fin n → Bool) (Fin (n * n + 1)) K :=
    Matrix.of fun x k =>
      if hk : k.1 < n * n then corrVertex K n x ⟨k.1, hk⟩ else 1
  let V : Matrix (Fin (n * n + 1)) (Fin n → Bool) K :=
    Matrix.of fun k y =>
      if hk : k.1 < n * n then -corrFacetA K n y ⟨k.1, hk⟩ else corrFacetB K n y
  have hUV : U * V = corrSlackMatrix K n := by
    rw [← slackMatrix_corrPolytope_eq (K := K) n]
    ext x y
    rw [Matrix.mul_apply, slackMatrix_apply]
    simp only [U, V, Matrix.of_apply, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.is_lt,
      ↓reduceDIte, Fin.val_last, lt_self_iff_false, one_mul]
    have hneg :
        ∑ t : Fin (n * n), corrVertex K n x t * -corrFacetA K n y t =
          -(∑ t : Fin (n * n), corrFacetA K n y t * corrVertex K n x t) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun t _ => by ring
    rw [hneg]
    ring
  rw [← hUV]
  exact (Matrix.rank_mul_le_left U V).trans
    ((Matrix.rank_le_card_width U).trans (Fintype.card_fin (n * n + 1)).le)

/-- An explicit `(n + 1)`-element fooling set for `corrSlackMatrix K n`, consisting of
`(0, 1)` together with `(e_i, 1 - e_i)` for `i : Fin n`. -/
def corrFoolingSet (n : ℕ) : Finset ((Fin n → Bool) × (Fin n → Bool)) :=
  insert ((fun _ => false), (fun _ => true))
    (Finset.univ.image fun i : Fin n => (fun t => decide (t = i), fun t => decide (t ≠ i)))

theorem corrFoolingSet_card (n : ℕ) : (corrFoolingSet n).card = n + 1 := by
  unfold corrFoolingSet
  rw [Finset.card_insert_of_notMem, Finset.card_image_of_injective]
  · simp
  · intro i j hij
    have hfst := congr_fun (congr_arg Prod.fst hij) i
    simpa using hfst
  · intro hmem
    rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
    have hfst := congr_fun (congr_arg Prod.fst hi) i
    simp at hfst

theorem isFoolingSet_corrSlackMatrix (n : ℕ) :
    IsFoolingSet (corrSlackMatrix K n) (corrFoolingSet n) := by
  have hdot_unit : ∀ (i : Fin n) (y : Fin n → Bool),
      (∑ t : Fin n, if (decide (t = i) && y t) then (1 : K) else 0) =
        if y i then 1 else 0 := by
    intro i y
    rw [Finset.sum_eq_single i]
    · simp
    · intro t _ hti
      simp [hti]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  constructor
  · intro p hp
    simp only [corrFoolingSet, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
      true_and] at hp
    rcases hp with rfl | ⟨i, rfl⟩
    · simp [corrSlackMatrix]
    · rw [corrSlackMatrix, Matrix.of_apply, hdot_unit]
      simp
  · intro p hp q hq hne
    simp only [corrFoolingSet, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
      true_and] at hp hq
    rcases hp with rfl | ⟨i, rfl⟩
    · rcases hq with rfl | ⟨j, rfl⟩
      · exact absurd rfl hne
      · right
        rw [corrSlackMatrix, Matrix.of_apply, hdot_unit]
        simp
    · rcases hq with rfl | ⟨j, rfl⟩
      · left
        rw [corrSlackMatrix, Matrix.of_apply, hdot_unit]
        simp
      · have hij : i ≠ j := fun h => hne (by subst h; rfl)
        left
        rw [corrSlackMatrix, Matrix.of_apply, hdot_unit]
        simp [hij]

/-- Every extended formulation of `COR(n)` (and every nonnegative factorization of
`corrSlackMatrix K n`) requires size at least `n + 1`. -/
theorem corrSlackMatrix_nonnegRank_ge (n : ℕ) :
    n + 1 ≤ nonnegRank (corrSlackMatrix K n) := by
  rw [← corrFoolingSet_card n]
  exact foolingSet_card_le_nonnegRank (isFoolingSet_corrSlackMatrix n)
    ⟨Fintype.card (Fin n → Bool), hasNonnegFact_card_rows (isNonneg_corrSlackMatrix n)⟩

/-! #### 4.4 Exponential Extended Formulation Lower Bound -/

/-- **General submatrix reduction**: if ANY polytope `(A, b, v)` contains `disjMatrix K n` as a
submatrix of its slack matrix, then EVERY extended formulation of `(A, b, v)` has size at least
`2^n`. -/
theorem extendedFormulation_ge_of_disjMatrix_submatrix {d n r : ℕ} {ι κ : Type*}
    {A : Matrix κ (Fin d) K} {b : κ → K} {v : ι → Fin d → K}
    (f : (Fin n → Bool) → ι) (g : (Fin n → Bool) → κ)
    (hsub : (slackMatrix A b v).submatrix f g = disjMatrix K n)
    (hef : HasExtendedFormulation A b v r) : 2 ^ n ≤ r := by
  rw [← disjFoolingSet_card n]
  refine foolingSet_card_le_of_ef_submatrix f g ?_ hef
  rw [hsub]
  exact isFoolingSet_disjMatrix n

theorem extensionComplexity_ge_of_disjMatrix_submatrix {d n : ℕ} {ι κ : Type*} [Fintype κ]
    {A : Matrix κ (Fin d) K} {b : κ → K} {v : ι → Fin d → K}
    (hv : ∀ i j, (A *ᵥ v i) j ≤ b j)
    (f : (Fin n → Bool) → ι) (g : (Fin n → Bool) → κ)
    (hsub : (slackMatrix A b v).submatrix f g = disjMatrix K n) :
    2 ^ n ≤ extensionComplexity A b v := by
  rw [← disjFoolingSet_card n]
  refine foolingSet_card_le_extensionComplexity hv f g ?_
  rw [hsub]
  exact isFoolingSet_disjMatrix n

/-- Equivalence between `Fin n → Bool` and `Fin (2^n)` for indexing ambient coordinates of the
disjointness-slack polytope. -/
noncomputable def boolFunEquivFin (n : ℕ) : (Fin n → Bool) ≃ Fin (2 ^ n) :=
  (Fintype.equivFin (Fin n → Bool)).trans (finCongr (by simp [Fintype.card_pi]))

/-- Vertices of the disjointness-slack polytope in `K^{2^n}`: the `2^n` standard basis vectors. -/
noncomputable def disjPolytopeV (K : Type*) [Zero K] [One K] (n : ℕ) :
    (Fin n → Bool) → Fin (2 ^ n) → K :=
  fun x => Pi.single (boolFunEquivFin n x) 1

/-- Facet matrix of the disjointness-slack polytope in `K^{2^n}`: entry `(y, e x)` is `0` if `x`
and `y` are disjoint, and `1` otherwise. -/
noncomputable def disjPolytopeA (K : Type*) [Zero K] [One K] (n : ℕ) :
    Matrix (Fin n → Bool) (Fin (2 ^ n)) K :=
  Matrix.of fun y t =>
    if ∀ i : Fin n, !((boolFunEquivFin n).symm t i && y i) then 0 else 1

/-- Right-hand side vector `b_y = 1` of the disjointness-slack polytope. -/
def disjPolytopeB (K : Type*) [One K] (n : ℕ) : (Fin n → Bool) → K :=
  fun _ => 1

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The slack matrix of `(disjPolytopeA K n, disjPolytopeB K n, disjPolytopeV K n)` is
identically `disjMatrix K n`. -/
theorem slackMatrix_disjPolytope_eq (n : ℕ) :
    slackMatrix (disjPolytopeA K n) (disjPolytopeB K n) (disjPolytopeV K n) =
      disjMatrix K n := by
  ext x y
  rw [slackMatrix_apply, disjPolytopeB, disjPolytopeV, disjPolytopeA, disjMatrix, Matrix.of_apply]
  simp only [Matrix.of_apply, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, Equiv.symm_apply_apply]
  split_ifs <;> simp

/-- The disjointness-slack polytope has **exact extension complexity `2^n`**. -/
theorem disjPolytope_extensionComplexity_eq (n : ℕ) :
    extensionComplexity (disjPolytopeA K n) (disjPolytopeB K n) (disjPolytopeV K n) = 2 ^ n := by
  rw [extensionComplexity_eq_nonnegRank, slackMatrix_disjPolytope_eq, nonnegRank_disjMatrix_eq]

/-- **Exponential Extended Formulation Lower Bound**:
Every extended formulation of the disjointness-slack polytope has size at least `2^n`. -/
theorem extendedFormulation_exp_lower_bound (n r : ℕ)
    (hef : HasExtendedFormulation (disjPolytopeA K n) (disjPolytopeB K n)
      (disjPolytopeV K n) r) : 2 ^ n ≤ r := by
  have h := nonnegRank_slackMatrix_le_of_ef hef
  rwa [slackMatrix_disjPolytope_eq, nonnegRank_disjMatrix_eq] at h

/-! #### 4.5 Contrast: The `d`-Dimensional Cross-Polytope (`2^d` Facets, Linear `2d` Extension) -/

/-- Sign helper `true ↦ 1`, `false ↦ -1`. -/
def boolSign (K : Type*) [One K] [Neg K] (s : Bool) : K :=
  if s then 1 else -1

/-- The `2d` vertices `± e_t` of the `d`-dimensional cross-polytope `B₁ᵈ = {x ∈ Kᵈ | ∑ |x_t| ≤ 1}`.
-/
def crossPolytopeV (K : Type*) [Zero K] [One K] [Neg K] (d : ℕ) :
    (Bool × Fin d) → Fin d → K :=
  fun p => Pi.single p.2 (boolSign K p.1)

/-- The `2^d` facet normals `σ ∈ {±1}ᵈ` of the `d`-dimensional cross-polytope. -/
def crossPolytopeA (K : Type*) [One K] [Neg K] (d : ℕ) :
    Matrix (Fin d → Bool) (Fin d) K :=
  Matrix.of fun σ t => boolSign K (σ t)

/-- Right-hand side vector `b_σ = 1` for the `2^d` facets of the cross-polytope. -/
def crossPolytopeB (K : Type*) [One K] (d : ℕ) : (Fin d → Bool) → K :=
  fun _ => 1

/-- Every vertex of the cross-polytope satisfies all `2^d` facet inequalities. -/
theorem crossPolytope_valid (d : ℕ) (p : Bool × Fin d) (σ : Fin d → Bool) :
    (crossPolytopeA K d *ᵥ crossPolytopeV K d p) σ ≤ crossPolytopeB K d σ := by
  simp only [Matrix.mulVec, dotProduct, crossPolytopeA, crossPolytopeV, crossPolytopeB,
    Matrix.of_apply, Pi.single_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, boolSign]
  cases hp : p.1 <;> cases hσ : σ p.2 <;> norm_num

/-- **Linear-size extended formulation of the `d`-dimensional cross-polytope**:
Although `B₁ᵈ` has `2^d` facets, introducing `d` auxiliary variables `y_t` with the single
equality `∑_t y_t = 1` and the `2d` inequalities `x_t - y_t ≤ 0` and `-x_t - y_t ≤ 0` yields an
exact extended formulation of size `2 * d`. -/
theorem crossPolytope_hasExtendedFormulation (d : ℕ) :
    HasExtendedFormulation (crossPolytopeA K d) (crossPolytopeB K d)
      (crossPolytopeV K d) (2 * d) := by
  let e : Fin (d + d) ≃ Fin (2 * d) := finCongr (by omega)
  refine ⟨{
    numAux := d
    numEq := 1
    C := 0
    D := Matrix.of fun _ _ => (1 : K)
    g := fun _ => (1 : K)
    E := Matrix.of fun k t =>
      Fin.addCases
        (fun i => if i = t then (1 : K) else 0)
        (fun i => if i = t then (-1 : K) else 0)
        (e.symm k)
    F := Matrix.of fun k t =>
      Fin.addCases
        (fun i => if i = t then (-1 : K) else 0)
        (fun i => if i = t then (-1 : K) else 0)
        (e.symm k)
    h := 0
    vertexLift := fun p => Pi.single p.2 (1 : K)
    vertexLift_eq := ?_
    vertexLift_le := ?_
    dualEq := fun _ _ => (1 : K)
    dualIneq := fun σ k =>
      Fin.addCases
        (fun i => if σ i then (1 : K) else 0)
        (fun i => if σ i then (0 : K) else 1)
        (e.symm k)
    dualIneq_nonneg := ?_
    dual_x := ?_
    dual_y := ?_
    dual_rhs := ?_
  }⟩
  · intro p
    ext q
    simp only [Pi.add_apply, zero_mulVec, Pi.zero_apply, zero_add, Matrix.mulVec, dotProduct,
      Matrix.of_apply, one_mul, Pi.single_apply, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  · intro p k
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, crossPolytopeV,
      Pi.single_apply, Pi.zero_apply]
    refine Fin.addCases (fun i => ?_) (fun i => ?_) (e.symm k)
    · simp only [Fin.addCases_left, ite_mul, one_mul, neg_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte]
      by_cases hpi : p.2 = i
      · subst hpi
        cases hp : p.1 <;> simp [boolSign]
      · simp [Ne.symm hpi]
    · simp only [Fin.addCases_right, ite_mul, one_mul, neg_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte]
      by_cases hpi : p.2 = i
      · subst hpi
        cases hp : p.1 <;> simp [boolSign]
      · simp [Ne.symm hpi]
  · intro σ k
    refine Fin.addCases (fun i => ?_) (fun i => ?_) (e.symm k)
    · simp only [Fin.addCases_left]
      split_ifs <;> simp
    · simp only [Fin.addCases_right]
      split_ifs <;> simp
  · intro σ
    ext t
    simp only [Pi.add_apply, transpose_zero, zero_mulVec, Pi.zero_apply, zero_add, Matrix.mulVec,
      dotProduct, transpose_apply, Matrix.of_apply, crossPolytopeA]
    rw [← e.sum_comp]
    simp only [Equiv.symm_apply_apply, Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right,
      ite_mul, one_mul, neg_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    cases hσ : σ t <;> simp [boolSign]
  · intro σ
    ext t
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, transpose_apply, Matrix.of_apply,
      Pi.zero_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, mul_one]
    rw [← e.sum_comp]
    simp only [Equiv.symm_apply_apply, Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right,
      ite_mul, neg_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    cases hσ : σ t <;> simp
  · intro σ
    simp only [dotProduct, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, mul_one, crossPolytopeB]

/-- The `d`-dimensional cross-polytope has `2^d` facets yet extension complexity at most `2 * d`.
-/
theorem crossPolytope_extensionComplexity_le (d : ℕ) :
    extensionComplexity (crossPolytopeA K d) (crossPolytopeB K d) (crossPolytopeV K d) ≤
      2 * d :=
  Nat.sInf_le (crossPolytope_hasExtendedFormulation d)

end ConcreteBounds

end ComplexityTheory
