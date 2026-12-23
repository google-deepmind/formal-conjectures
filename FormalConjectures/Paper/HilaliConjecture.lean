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
of formal dimension at most $16$. The general conjecture remains open.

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

/-! ### The point -/

/-- The Sullivan model of a point. -/
abbrev PointAlg := Unit →₀ ℚ

/-- The model of a point has cohomology dimension `1`. -/
@[category test, AMS 55]
theorem point_cohomDim :
    Module.finrank ℚ
        (LinearMap.ker (0 : PointAlg →ₗ[ℚ] PointAlg) ⧸
          (LinearMap.range (0 : PointAlg →ₗ[ℚ] PointAlg)).comap
            (LinearMap.ker (0 : PointAlg →ₗ[ℚ] PointAlg)).subtype) = 1 := by
  rw [cohomDim_zero_diff, Module.finrank_finsupp_self]
  simp

/-- The point satisfies the Hilali bound: $0 \le 1$. -/
@[category test, AMS 55]
theorem hilali_point : 0 ≤ 1 :=
  Nat.zero_le _

/-! ### Odd spheres -/

/-- The exterior algebra on one odd generator. -/
abbrev OddSphereAlg := Fin 2 →₀ ℚ

/-- An odd sphere has $\dim V = 1$ and $\dim H^* = 2$. -/
@[category test, AMS 55]
theorem odd_sphere_model :
    Module.finrank ℚ
        (LinearMap.ker (0 : OddSphereAlg →ₗ[ℚ] OddSphereAlg) ⧸
          (LinearMap.range (0 : OddSphereAlg →ₗ[ℚ] OddSphereAlg)).comap
            (LinearMap.ker (0 : OddSphereAlg →ₗ[ℚ] OddSphereAlg)).subtype) = 2 ∧
      1 ≤ 2 := by
  constructor
  · rw [cohomDim_zero_diff, Module.finrank_finsupp_self]
    simp
  · exact Nat.le_succ _

/-! ### Even spheres -/

/-- Monomials $x^a$ and $x^a y$ in the minimal model of an even sphere. -/
abbrev EvenSphereAlg := (ℕ × Fin 2) →₀ ℚ

/-- The differential sends $x^a y$ to $x^{a+2}$ and kills every power of $x$. -/
noncomputable def evenSphereDiffFun : ℕ × Fin 2 → EvenSphereAlg
  | (a, b) => if b = 0 then 0 else Finsupp.single (a + 2, 0) 1

/-- The differential of the even-sphere model. -/
noncomputable def evenSphereDiff : EvenSphereAlg →ₗ[ℚ] EvenSphereAlg :=
  Finsupp.linearCombination ℚ evenSphereDiffFun

@[category test, AMS 55]
lemma evenSphereDiff_apply (f : EvenSphereAlg) (p : ℕ × Fin 2) :
    evenSphereDiff f p = ∑ q ∈ f.support, f q * evenSphereDiffFun q p := by
  simp [evenSphereDiff, Finsupp.linearCombination_apply, Finsupp.sum]

@[category test, AMS 55]
lemma evenSphereDiff_coeff_y (f : EvenSphereAlg) (a : ℕ) : evenSphereDiff f (a, 1) = 0 := by
  rw [evenSphereDiff_apply]
  refine Finset.sum_eq_zero ?_
  intro q hq
  rcases q with ⟨b, c⟩
  by_cases hc : c = 0
  · simp [evenSphereDiffFun, hc]
  · have hc1 : c = 1 := Fin.eq_one_of_ne_zero c hc
    have hne : ((b + 2, (0 : Fin 2)) ≠ (a, 1)) := by simp
    rw [hc1]
    simp [evenSphereDiffFun]

@[category test, AMS 55]
lemma evenSphereDiff_coeff_x_lt (f : EvenSphereAlg) {a : ℕ} (ha : a < 2) :
    evenSphereDiff f (a, 0) = 0 := by
  rw [evenSphereDiff_apply]
  refine Finset.sum_eq_zero ?_
  intro q hq
  rcases q with ⟨b, c⟩
  by_cases hc : c = 0
  · simp [evenSphereDiffFun, hc]
  · have hc1 : c = 1 := Fin.eq_one_of_ne_zero c hc
    have hne : ((b + 2, (0 : Fin 2)) ≠ (a, 0)) := by
      intro h
      have : b + 2 = a := congrArg Prod.fst h
      omega
    rw [hc1]
    simp [evenSphereDiffFun]
    exact Or.inr (Finsupp.single_eq_of_ne hne.symm)

@[category test, AMS 55]
lemma evenSphereDiff_coeff_x_ge (f : EvenSphereAlg) {a : ℕ} (ha : 2 ≤ a) :
    evenSphereDiff f (a, 0) = f (a - 2, 1) := by
  rw [evenSphereDiff_apply]
  classical
  by_cases hmem : (a - 2, (1 : Fin 2)) ∈ f.support
  · rw [Finset.sum_eq_single (a - 2, (1 : Fin 2))]
    · have hidx : a - 2 + 2 = a := Nat.sub_add_cancel ha
      simp [evenSphereDiffFun, hidx]
    · intro q hq hne
      rcases q with ⟨b, c⟩
      by_cases hc : c = 0
      · simp [evenSphereDiffFun, hc]
      · have hc1 : c = 1 := Fin.eq_one_of_ne_zero c hc
        have hb : b ≠ a - 2 := by
          intro hb
          exact hne (Prod.ext hb hc1)
        have hne' : ((b + 2, (0 : Fin 2)) ≠ (a, 0)) := by
          intro h
          have : b + 2 = a := congrArg Prod.fst h
          omega
        rw [hc1]
        simp [evenSphereDiffFun]
        exact Or.inr (Finsupp.single_eq_of_ne hne'.symm)
    · intro h
      exact (h hmem).elim
  · have hf : f (a - 2, 1) = 0 := Finsupp.notMem_support_iff.mp hmem
    rw [hf]
    refine Finset.sum_eq_zero ?_
    intro q hq
    rcases q with ⟨b, c⟩
    by_cases hc : c = 0
    · simp [evenSphereDiffFun, hc]
    · have hc1 : c = 1 := Fin.eq_one_of_ne_zero c hc
      by_cases hb : b = a - 2
      · subst hb
        rw [hc1] at hq
        exact (hmem hq).elim
      · have hne' : ((b + 2, (0 : Fin 2)) ≠ (a, 0)) := by
          intro h
          have : b + 2 = a := congrArg Prod.fst h
          omega
        rw [hc1]
        simp [evenSphereDiffFun]
        exact Or.inr (Finsupp.single_eq_of_ne hne'.symm)

@[category test, AMS 55]
lemma evenSphere_mem_ker (f : EvenSphereAlg) :
    f ∈ LinearMap.ker evenSphereDiff ↔ ∀ a, f (a, 1) = 0 := by
  constructor
  · intro hf a
    have h := congrArg (fun g : EvenSphereAlg => g (a + 2, 0)) (LinearMap.mem_ker.mp hf)
    have hcoeff := evenSphereDiff_coeff_x_ge f (a := a + 2) (by omega)
    simpa [hcoeff] using h
  · intro hf
    ext p
    rcases p with ⟨a, b⟩
    fin_cases b
    · by_cases ha : a < 2
      · simpa [LinearMap.mem_ker] using evenSphereDiff_coeff_x_lt f ha
      · have hcoeff := evenSphereDiff_coeff_x_ge f (Nat.le_of_not_gt ha)
        simp [hcoeff, hf]
    · simpa [LinearMap.mem_ker] using evenSphereDiff_coeff_y f a

@[category test, AMS 55]
lemma evenSphereDiff_sq : evenSphereDiff.comp evenSphereDiff = 0 := by
  apply LinearMap.ext
  intro f
  have hy : ∀ a, evenSphereDiff f (a, 1) = 0 := evenSphereDiff_coeff_y f
  exact LinearMap.mem_ker.mp ((evenSphere_mem_ker (evenSphereDiff f)).2 hy)

/-- The coefficient of $x^a$ in a cocycle can be removed by a coboundary when $a \ge 2$. -/
@[category test, AMS 55]
lemma evenSphere_reduce (f : LinearMap.ker evenSphereDiff) :
    ∃ g : EvenSphereAlg,
      ∀ a, ((f.1 - evenSphereDiff g) (a, 0) = if a < 2 then f.1 (a, 0) else 0) ∧
        (f.1 - evenSphereDiff g) (a, 1) = 0 := by
  classical
  let g : EvenSphereAlg :=
    f.1.support.sum fun p =>
      if h : p.2 = 0 ∧ 2 ≤ p.1 then Finsupp.single (p.1 - 2, 1) (f.1 p) else 0
  refine ⟨g, fun a => ?_⟩
  have hy : ∀ b, f.1 (b, 1) = 0 := (evenSphere_mem_ker f.1).1 f.2
  constructor
  · by_cases ha : a < 2
    · simp [ha, evenSphereDiff_coeff_x_lt (f := g) ha]
    · have hge : 2 ≤ a := Nat.le_of_not_gt ha
      have hcoeff := evenSphereDiff_coeff_x_ge g hge
      simp [ha, hcoeff]
      have hg : g (a - 2, 1) = f.1 (a, 0) := by
        change (∑ p ∈ f.1.support,
            (if h : p.2 = 0 ∧ 2 ≤ p.1 then Finsupp.single (p.1 - 2, 1) (f.1 p) else 0))
              (a - 2, 1) = f.1 (a, 0)
        rw [Finsupp.finsetSum_apply]
        by_cases hmem : (a, (0 : Fin 2)) ∈ f.1.support
        · rw [Finset.sum_eq_single (a, (0 : Fin 2))]
          · have hcond : (0 : Fin 2) = 0 ∧ 2 ≤ a := ⟨rfl, hge⟩
            have hidx : a - 2 + 2 = a := Nat.sub_add_cancel hge
            simp [hcond]
          · intro p hp hne
            split_ifs with hp2
            · have hne' : (p.1 - 2, (1 : Fin 2)) ≠ (a - 2, 1) := by
                intro hidx
                have : p.1 - 2 = a - 2 := congrArg Prod.fst hidx
                have hp1 : p.1 = a := by omega
                exact hne (Prod.ext hp1 hp2.1)
              simp [Finsupp.single_eq_of_ne hne'.symm]
            · simp
          · intro h
            exact (h hmem).elim
        · have hf0 : f.1 (a, 0) = 0 := Finsupp.notMem_support_iff.mp hmem
          rw [hf0]
          refine Finset.sum_eq_zero ?_
          intro p hp
          split_ifs with hp2
          · have hne' : (p.1 - 2, (1 : Fin 2)) ≠ (a - 2, 1) := by
              intro hidx
              have : p.1 = a := by
                have := congrArg Prod.fst hidx
                omega
              have hp' : p = (a, 0) := Prod.ext this hp2.1
              exact hmem (hp' ▸ hp)
            simp [Finsupp.single_eq_of_ne hne'.symm]
          · simp
      rw [hg]
      simp
  · simp [hy a, evenSphereDiff_coeff_y]

/-- The projection of a cocycle to the coefficients of $1$ and $x$. -/
def evenSphereProj (f : LinearMap.ker evenSphereDiff) : ℚ × ℚ :=
  (f.1 (0, 0), f.1 (1, 0))

/-- An even sphere has $\dim V = 2$ and $\dim H^* = 2$. -/
@[category test, AMS 55]
theorem even_sphere_model :
    Module.finrank ℚ
        (LinearMap.ker evenSphereDiff ⧸
          (LinearMap.range evenSphereDiff).comap (LinearMap.ker evenSphereDiff).subtype) = 2 ∧
      2 ≤ 2 := by
  let proj : LinearMap.ker evenSphereDiff →ₗ[ℚ] ℚ × ℚ :=
    { toFun := evenSphereProj
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hsurj : Function.Surjective proj := by
    intro q
    let f : EvenSphereAlg := Finsupp.single (0, 0) q.1 + Finsupp.single (1, 0) q.2
    have hf : f ∈ LinearMap.ker evenSphereDiff := by
      rw [evenSphere_mem_ker]
      intro a
      simp [f]
    refine ⟨⟨f, hf⟩, ?_⟩
    apply Prod.ext
    · change f (0, 0) = q.1
      simp [f]
    · change f (1, 0) = q.2
      simp [f]
  have hker : LinearMap.ker proj =
      (LinearMap.range evenSphereDiff).comap (LinearMap.ker evenSphereDiff).subtype := by
    ext f
    constructor
    · intro hf
      obtain ⟨g, hg⟩ := evenSphere_reduce f
      have hf0 : f.1 (0, 0) = 0 := congrArg Prod.fst hf
      have hf1 : f.1 (1, 0) = 0 := congrArg Prod.snd hf
      have heq : f.1 = evenSphereDiff g := by
        ext p
        rcases p with ⟨a, b⟩
        fin_cases b
        · have hred := (hg a).1
          by_cases ha : a < 2
          · have hcases : a = 0 ∨ a = 1 := by omega
            rcases hcases with rfl | rfl
            · have hleft : (f.1 - evenSphereDiff g) (0, 0) = f.1 (0, 0) := by
                simpa using hred
              have hdiff : evenSphereDiff g (0, 0) = 0 := by
                have := hleft
                simp [hf0] at this
                linarith
              simp [hf0, hdiff]
            · have hleft : (f.1 - evenSphereDiff g) (1, 0) = f.1 (1, 0) := by
                simpa using hred
              have hdiff : evenSphereDiff g (1, 0) = 0 := by
                have := hleft
                simp [hf1] at this
                linarith
              simp [hf1, hdiff]
          · have hleft : (f.1 - evenSphereDiff g) (a, 0) = 0 := by
              simpa [ha] using hred
            have : f.1 (a, 0) = evenSphereDiff g (a, 0) := by
              have := hleft
              simp at this
              linarith
            exact this
        · have hred := (hg a).2
          have hy : f.1 (a, 1) = 0 := (evenSphere_mem_ker f.1).1 f.2 a
          have hd : evenSphereDiff g (a, 1) = 0 := evenSphereDiff_coeff_y g a
          simp [hy, hd]
      exact ⟨g, heq.symm⟩
    · intro hf
      obtain ⟨g, hg⟩ := hf
      apply Prod.ext
      · have h0 : evenSphereDiff g (0, 0) = 0 := evenSphereDiff_coeff_x_lt g (by omega)
        have : f.1 (0, 0) = 0 := by
          change evenSphereDiff.ker.subtype f (0, 0) = 0
          rw [← hg, h0]
        exact this
      · have h1 : evenSphereDiff g (1, 0) = 0 := evenSphereDiff_coeff_x_lt g (by omega)
        have : f.1 (1, 0) = 0 := by
          change evenSphereDiff.ker.subtype f (1, 0) = 0
          rw [← hg, h1]
        exact this
  let e := (Submodule.quotEquivOfEq _ _ hker.symm).trans (proj.quotKerEquivOfSurjective hsurj)
  constructor
  · rw [e.finrank_eq]
    simp
  · exact le_rfl

/-! ### Products of odd spheres and numerical bounds -/

/-- The exterior algebra on `k` odd generators. -/
abbrev OddProductAlg (k : ℕ) := (Fin k → Fin 2) →₀ ℚ

/-- A product of `k` odd spheres has cohomology dimension $2^k$. -/
@[category test, AMS 55]
theorem odd_product_cohomDim (k : ℕ) :
    Module.finrank ℚ
        (LinearMap.ker (0 : OddProductAlg k →ₗ[ℚ] OddProductAlg k) ⧸
          (LinearMap.range (0 : OddProductAlg k →ₗ[ℚ] OddProductAlg k)).comap
            (LinearMap.ker (0 : OddProductAlg k →ₗ[ℚ] OddProductAlg k)).subtype) =
      2 ^ k := by
  rw [cohomDim_zero_diff, Module.finrank_finsupp_self]
  simp

/-- When the differential vanishes on odd generators, $\dim V \le \dim H^*$. -/
@[category test, AMS 55]
theorem hilali_zero_diff_odd_product (k : ℕ) : k ≤ 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hpow : 1 ≤ 2 ^ k := Nat.succ_le_of_lt (Nat.two_pow_pos k)
    calc
      k + 1 ≤ 2 ^ k + 1 := Nat.succ_le_succ ih
      _ ≤ 2 ^ k + 2 ^ k := Nat.add_le_add_left hpow _
      _ = 2 ^ (k + 1) := by ring

/-- For $k \ge 1$, the product of $k$ even spheres satisfies $2k \le 2^k$. -/
@[category test, AMS 55]
theorem hilali_ineq_product_even_spheres (k : ℕ) (hk : 1 ≤ k) : 2 * k ≤ 2 ^ k := by
  induction k with
  | zero => cases hk
  | succ k ih =>
    cases k with
    | zero => simp
    | succ k =>
      have ih' : 2 * (k + 1) ≤ 2 ^ (k + 1) := ih (Nat.succ_le_succ (Nat.zero_le _))
      have hpow : 2 ≤ 2 ^ (k + 1) := by
        have h1 : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le _)
        simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) h1
      calc
        2 * (k + 2) = 2 * (k + 1) + 2 := by ring
        _ ≤ 2 ^ (k + 1) + 2 ^ (k + 1) := Nat.add_le_add ih' hpow
        _ = 2 ^ (k + 2) := by ring

end HilaliConjecture
