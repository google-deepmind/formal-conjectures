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
# The strong Atiyah conjecture for torsion-free groups over $\mathbb{C}$

Let $G$ be a group and let $B$ be a matrix over the complex group algebra $\mathbb{C}[G]$. Left
convolution makes $B$ a bounded operator on $\ell^2(G)^k$. The strong Atiyah conjecture asserts that
if $G$ is torsion-free, then the von Neumann dimension of $\ker B$ is an integer.

The conjecture is a theorem for several classes of groups, including torsion-free subgroups of
word-hyperbolic groups. It remains open for general torsion-free groups.

*References:*
- [Ati76] M. F. Atiyah, *Elliptic operators, discrete groups and von Neumann algebras*,
  Astérisque **32–33** (1976), 43–72.
- [Lin93] P. A. Linnell, *Division rings and group von Neumann algebras*, Forum Math. **5**
  (1993), 561–576.
- [Lüc02] W. Lück, *L²-Invariants: Theory and Applications to Geometry and K-Theory*,
  Ergebnisse der Mathematik und ihrer Grenzgebiete, Springer, 2002.
- [Sch02] T. Schick, *Integrality of L²-Betti numbers*, Math. Ann. **317** (2000), 727–750;
  erratum, Math. Ann. **322** (2002), 421–422.
- [BMM26] E. Bunina, A. Miasnikov and K. Muliarchyk, *The Strong Atiyah Conjecture for
  torsion-free subgroups of hyperbolic groups*, arXiv:2612.29630, 2026.

*AMS classification:* 20C07, 46L10.
-/

@[expose] public section

open scoped InnerProductSpace

namespace StrongAtiyahConjectureTorsionFree

/-- The Hilbert space $\ell^2(G)$. -/
noncomputable abbrev L2 (G : Type*) :=
  lp (fun _ : G => ℂ) 2

/-- The Hilbert space $\ell^2(G)^k$. -/
noncomputable abbrev L2Vec (G : Type*) (k : ℕ) :=
  PiLp 2 fun _ : Fin k => L2 G

variable {G : Type*} [Group G]

@[category API, AMS 20 46]
lemma two_toReal_pos : (0 : ℝ) < (2 : ENNReal).toReal := by
  norm_num

@[category API, AMS 20 46]
lemma memℓp_leftTranslate (g : G) {f : G → ℂ} (hf : Memℓp f 2) :
    Memℓp (fun x => f (g⁻¹ * x)) 2 := by
  rw [memℓp_gen_iff two_toReal_pos] at hf ⊢
  exact (Equiv.mulLeft g⁻¹).summable_iff.2 hf

/-- Left translation $(T_g f)(x) = f(g^{-1}x)$ on $\ell^2(G)$. -/
noncomputable def translate (g : G) : L2 G →L[ℂ] L2 G :=
  LinearMap.mkContinuous
    { toFun := fun f => ⟨fun x => f (g⁻¹ * x), memℓp_leftTranslate g f.2⟩
      map_add' := fun _ _ => lp.ext rfl
      map_smul' := fun _ _ => lp.ext rfl }
    1 fun f => by
    let Tf : L2 G := ⟨fun x => f (g⁻¹ * x), memℓp_leftTranslate g f.2⟩
    have hpow : ‖Tf‖ ^ (2 : ENNReal).toReal = ‖f‖ ^ (2 : ENNReal).toReal := by
      rw [lp.norm_rpow_eq_tsum two_toReal_pos, lp.norm_rpow_eq_tsum two_toReal_pos]
      exact (Equiv.mulLeft g⁻¹).tsum_eq fun x => ‖f x‖ ^ (2 : ENNReal).toReal
    have hnorm : ‖Tf‖ = ‖f‖ :=
      (Real.rpow_left_injOn two_toReal_pos.ne').eq_iff (norm_nonneg _) (norm_nonneg _) |>.1 hpow
    simpa [Tf] using hnorm.le

@[category API, AMS 20 46]
lemma translate_apply (g : G) (f : L2 G) (x : G) : translate g f x = f (g⁻¹ * x) :=
  rfl

@[category API, AMS 20 46]
lemma translate_one : translate (1 : G) = ContinuousLinearMap.id ℂ (L2 G) := by
  ext f x
  simp [translate_apply]

/-- Left convolution by a finitely supported function, as a bounded operator on $\ell^2(G)$. -/
noncomputable def leftConv (a : MonoidAlgebra ℂ G) : L2 G →L[ℂ] L2 G :=
  a.coeff.sum fun g c => c • translate g

@[category API, AMS 20 46]
lemma leftConv_zero : leftConv (0 : MonoidAlgebra ℂ G) = 0 := by
  simp [leftConv]

@[category API, AMS 20 46]
lemma leftConv_apply (a : MonoidAlgebra ℂ G) (f : L2 G) :
    leftConv a f = a.coeff.sum fun g c => c • translate g f := by
  simp [leftConv, Finsupp.sum]

@[category API, AMS 20 46]
lemma leftConv_one : leftConv (1 : MonoidAlgebra ℂ G) = ContinuousLinearMap.id ℂ (L2 G) := by
  ext f x
  rw [leftConv_apply, MonoidAlgebra.one_def, MonoidAlgebra.coeff_single,
    Finsupp.sum_single_index (by simp)]
  simp [translate_apply]

/-- The inclusion of the $j$-th copy of $\ell^2(G)$ into $\ell^2(G)^k$. -/
noncomputable def incl {k : ℕ} (j : Fin k) : L2 G →L[ℂ] L2Vec G k :=
  LinearMap.mkContinuous
    { toFun := fun f => PiLp.single 2 j f
      map_add' := fun f g => by
        ext i
        by_cases h : i = j <;> simp [h]
      map_smul' := fun c f => by
        ext i
        by_cases h : i = j <;> simp [h] }
    1 fun f => by simp

omit [Group G] in
@[category API, AMS 20 46]
lemma incl_apply {k : ℕ} (j i : Fin k) (f : L2 G) :
    incl j f i = if i = j then f else 0 := by
  dsimp [incl]
  by_cases h : i = j
  · subst h
    simp
  · simp [h]

/-- The bounded operator $\ell^2(G)^k \to \ell^2(G)^\ell$ induced by a matrix over $\mathbb{C}[G]$. -/
noncomputable def matrixOp {l k : ℕ} (B : Matrix (Fin l) (Fin k) (MonoidAlgebra ℂ G)) :
    L2Vec G k →L[ℂ] L2Vec G l :=
  ∑ i : Fin l, ∑ j : Fin k, (incl i).comp ((leftConv (B i j)).comp (PiLp.proj 2 _ j))

omit [Group G] in
@[category API, AMS 20 46]
lemma sum_apply_coord {k : ℕ} {ι : Type*} (s : Finset ι) (f : ι → L2Vec G k) (i : Fin k) :
    (∑ x ∈ s, f x) i = ∑ x ∈ s, f x i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [ha, ih]

@[category API, AMS 20 46]
lemma matrixOp_apply {l k : ℕ} (B : Matrix (Fin l) (Fin k) (MonoidAlgebra ℂ G))
    (v : L2Vec G k) (i : Fin l) :
    matrixOp B v i = ∑ j : Fin k, leftConv (B i j) (v j) := by
  simp only [matrixOp, sum_apply, sum_apply_coord, ContinuousLinearMap.comp_apply]
  rw [Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp [incl_apply]
  · intro i' _ hi'
    refine Finset.sum_eq_zero fun j _ => ?_
    simp [incl_apply, hi'.symm]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

@[category API, AMS 20 46]
lemma matrixOp_zero {l k : ℕ} :
    matrixOp (0 : Matrix (Fin l) (Fin k) (MonoidAlgebra ℂ G)) = 0 := by
  ext v i
  simp [matrixOp_apply, leftConv_zero]

@[category API, AMS 20 46]
lemma matrixOp_one {k : ℕ} :
    matrixOp (1 : Matrix (Fin k) (Fin k) (MonoidAlgebra ℂ G)) =
      ContinuousLinearMap.id ℂ (L2Vec G k) := by
  ext v i
  simp only [matrixOp_apply, ContinuousLinearMap.id_apply]
  rw [Finset.sum_eq_single i]
  · simp [Matrix.one_apply_eq, leftConv_one]
  · intro j _ hj
    simp [Matrix.one_apply_ne hj.symm, leftConv_zero]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

/-- The unit vector $\delta_1$ in $\ell^2(G)$. -/
noncomputable def delta : L2 G :=
  letI : DecidableEq G := Classical.decEq G
  lp.single 2 (1 : G) (1 : ℂ)

/-- The standard basis vector of $\ell^2(G)^k$ with $\delta_1$ in coordinate $j$. -/
noncomputable def deltaVec (k : ℕ) (j : Fin k) : L2Vec G k :=
  PiLp.single 2 j (delta (G := G))

@[category API, AMS 20 46]
lemma norm_delta : ‖delta (G := G)‖ = 1 := by
  let : DecidableEq G := Classical.decEq G
  simp [delta, lp.norm_single]

@[category API, AMS 20 46]
lemma norm_deltaVec {k : ℕ} (j : Fin k) : ‖deltaVec (G := G) k j‖ = 1 := by
  simp [deltaVec, norm_delta]

/-- The kernel of the operator induced by $B$. -/
noncomputable abbrev kerB {l k : ℕ} (B : Matrix (Fin l) (Fin k) (MonoidAlgebra ℂ G)) :
    Submodule ℂ (L2Vec G k) :=
  (matrixOp B).ker

/-- The von Neumann dimension of $\ker B$, computed as $\sum_j \operatorname{Re}\langle P e_j, e_j\rangle$. -/
noncomputable def vonNeumannDimKer {l k : ℕ}
    (B : Matrix (Fin l) (Fin k) (MonoidAlgebra ℂ G)) : ℝ :=
  ∑ j : Fin k, Complex.re ⟪(kerB B).starProjection (deltaVec (G := G) k j),
    deltaVec (G := G) k j⟫_ℂ

/-- The von Neumann dimension of a kernel is nonnegative. -/
@[category test, AMS 20 46]
theorem vonNeumannDimKer_nonneg {l k : ℕ}
    (B : Matrix (Fin l) (Fin k) (MonoidAlgebra ℂ G)) :
    0 ≤ vonNeumannDimKer B :=
  Finset.sum_nonneg fun _ _ => (kerB B).re_inner_starProjection_nonneg _

/-- The von Neumann dimension of a kernel in $\ell^2(G)^k$ is at most $k$. -/
@[category test, AMS 20 46]
theorem vonNeumannDimKer_le {l k : ℕ}
    (B : Matrix (Fin l) (Fin k) (MonoidAlgebra ℂ G)) :
    vonNeumannDimKer B ≤ k := by
  have hterm : ∀ j : Fin k,
      Complex.re ⟪(kerB B).starProjection (deltaVec (G := G) k j),
        deltaVec (G := G) k j⟫_ℂ ≤ 1 := by
    intro j
    have hsq := (kerB B).re_inner_starProjection_eq_normSq (deltaVec (G := G) k j)
    change RCLike.re ⟪(kerB B).starProjection (deltaVec (G := G) k j),
      deltaVec (G := G) k j⟫_ℂ ≤ 1
    rw [hsq]
    have hle : ‖(kerB B).orthogonalProjectionOnto (deltaVec (G := G) k j)‖ ≤ 1 := by
      have happ :=
        ContinuousLinearMap.le_opNorm ((kerB B).orthogonalProjectionOnto) (deltaVec (G := G) k j)
      have hop := (kerB B).orthogonalProjectionOnto_norm_le
      have hδ : ‖deltaVec (G := G) k j‖ = 1 := norm_deltaVec j
      nlinarith [norm_nonneg ((kerB B).orthogonalProjectionOnto (deltaVec (G := G) k j))]
    nlinarith [norm_nonneg ((kerB B).orthogonalProjectionOnto (deltaVec (G := G) k j))]
  calc
    vonNeumannDimKer B ≤ ∑ _ : Fin k, (1 : ℝ) :=
      Finset.sum_le_sum fun j _ => hterm j
    _ = k := by simp

/-- The zero matrix has kernel of von Neumann dimension $k$. -/
@[category test, AMS 20 46]
theorem vonNeumannDimKer_zero {l k : ℕ} :
    vonNeumannDimKer (G := G) (0 : Matrix (Fin l) (Fin k) (MonoidAlgebra ℂ G)) = k := by
  have hker : kerB (G := G) (0 : Matrix (Fin l) (Fin k) (MonoidAlgebra ℂ G)) = ⊤ := by
    ext v
    simp [kerB, matrixOp_zero]
  simp only [vonNeumannDimKer, hker, Submodule.starProjection_top, ContinuousLinearMap.id_apply]
  have hterm : ∀ j : Fin k, (⟪deltaVec (G := G) k j, deltaVec (G := G) k j⟫_ℂ).re = 1 := by
    intro j
    change RCLike.re ⟪deltaVec (G := G) k j, deltaVec (G := G) k j⟫_ℂ = 1
    rw [inner_self_eq_norm_sq, norm_deltaVec]
    norm_num
  calc
    ∑ j : Fin k, (⟪deltaVec (G := G) k j, deltaVec (G := G) k j⟫_ℂ).re
        = ∑ _j : Fin k, (1 : ℝ) := Finset.sum_congr rfl fun j _ => hterm j
    _ = k := by simp

/-- The identity matrix has kernel of von Neumann dimension $0$. -/
@[category test, AMS 20 46]
theorem vonNeumannDimKer_one {k : ℕ} :
    vonNeumannDimKer (G := G) (1 : Matrix (Fin k) (Fin k) (MonoidAlgebra ℂ G)) = 0 := by
  have hker : kerB (G := G) (1 : Matrix (Fin k) (Fin k) (MonoidAlgebra ℂ G)) = ⊥ := by
    ext v
    simp [kerB, matrixOp_one]
  simp [vonNeumannDimKer, hker, Submodule.starProjection_bot]

/-- The infinite cyclic group is torsion-free. -/
@[category test, AMS 20 46]
theorem isTorsionFree_int : Monoid.IsTorsionFree (Multiplicative ℤ) :=
  Monoid.IsTorsionFree.of_isMulTorsionFree

/--
The strong Atiyah conjecture for torsion-free groups over $\mathbb{C}$. If $G$ is torsion-free,
then for every matrix $B$ over $\mathbb{C}[G]$ the von Neumann dimension of $\ker B$ is an integer.
-/
@[category research open, AMS 20 46]
theorem strong_atiyah_conjecture_torsion_free :
    ∀ (G : Type) [Group G], Monoid.IsTorsionFree G →
      ∀ (l k : ℕ) (B : Matrix (Fin l) (Fin k) (MonoidAlgebra ℂ G)),
        ∃ n : ℕ, vonNeumannDimKer B = n := by
  sorry

end StrongAtiyahConjectureTorsionFree
