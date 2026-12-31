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
word-hyperbolic groups [BMM26]. It remains open for general torsion-free groups.

*References:*
- [Ati76] M. F. Atiyah, *Elliptic operators, discrete groups and von Neumann algebras*,
  Astérisque **32–33** (1976), 43–72.
- [Lin93] P. A. Linnell, *Division rings and group von Neumann algebras*, Forum Math. **5**
  (1993), 561–576.
- [Lüc02] W. Lück, *L²-Invariants: Theory and Applications to Geometry and K-Theory*,
  Ergebnisse der Mathematik und ihrer Grenzgebiete, Springer, 2002.
- [Sch02] T. Schick, *Integrality of L²-Betti numbers*, Math. Ann. **317** (2000), 727–750;
  erratum, Math. Ann. **322** (2002), 421–422,
  [arXiv:math/0001101](https://arxiv.org/pdf/math/0001101).
- [BMM26] E. Bunina, A. Miasnikov and K. Muliarchyk, *The Strong Atiyah Conjecture for
  torsion-free subgroups of hyperbolic groups*,
  [arXiv:2612.29630](https://arxiv.org/html/2612.29630v1), 2026.

*AMS classification:* 20C07, 46L10.
-/

@[expose] public section

open GroupConvolution
open scoped InnerProductSpace

namespace StrongAtiyahConjectureTorsionFree

variable {G : Type*} [Group G]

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
