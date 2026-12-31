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

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Data.Matrix.Basic

/-!
# Left convolution operators of group algebras on $\ell^2(G)^k$

Defines left translation on $\ell^2(G)$, left convolution by elements of the complex group
algebra $\mathbb{C}[G]$, and bounded matrix operators on $\ell^2(G)^k$.
-/

@[expose] public section

open scoped InnerProductSpace

namespace GroupConvolution

/-- The Hilbert space $\ell^2(G)$. -/
noncomputable abbrev L2 (G : Type*) :=
  lp (fun _ : G => ℂ) 2

/-- The Hilbert space $\ell^2(G)^k$. -/
noncomputable abbrev L2Vec (G : Type*) (k : ℕ) :=
  PiLp 2 fun _ : Fin k => L2 G

variable {G : Type*} [Group G]

lemma two_toReal_pos : (0 : ℝ) < (2 : ENNReal).toReal := by
  norm_num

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

lemma translate_apply (g : G) (f : L2 G) (x : G) : translate g f x = f (g⁻¹ * x) :=
  rfl

lemma translate_one : translate (1 : G) = ContinuousLinearMap.id ℂ (L2 G) := by
  ext f x
  simp [translate_apply]

/-- Left convolution by a finitely supported function, as a bounded operator on $\ell^2(G)$. -/
noncomputable def leftConv (a : MonoidAlgebra ℂ G) : L2 G →L[ℂ] L2 G :=
  a.coeff.sum fun g c => c • translate g

lemma leftConv_zero : leftConv (0 : MonoidAlgebra ℂ G) = 0 := by
  simp [leftConv]

lemma leftConv_apply (a : MonoidAlgebra ℂ G) (f : L2 G) :
    leftConv a f = a.coeff.sum fun g c => c • translate g f := by
  simp [leftConv, Finsupp.sum]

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
lemma sum_apply_coord {k : ℕ} {ι : Type*} (s : Finset ι) (f : ι → L2Vec G k) (i : Fin k) :
    (∑ x ∈ s, f x) i = ∑ x ∈ s, f x i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [ha, ih]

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

lemma matrixOp_zero {l k : ℕ} :
    matrixOp (0 : Matrix (Fin l) (Fin k) (MonoidAlgebra ℂ G)) = 0 := by
  ext v i
  simp [matrixOp_apply, leftConv_zero]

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

lemma norm_delta : ‖delta (G := G)‖ = 1 := by
  let : DecidableEq G := Classical.decEq G
  simp [delta, lp.norm_single]

lemma norm_deltaVec {k : ℕ} (j : Fin k) : ‖deltaVec (G := G) k j‖ = 1 := by
  simp [deltaVec, norm_delta]

end GroupConvolution
