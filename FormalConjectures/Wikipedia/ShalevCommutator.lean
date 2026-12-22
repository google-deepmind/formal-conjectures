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
# Shalev's conjecture on commutators in $\mathrm{SL}_n(\mathbb{Z}_p)$

*References:*
- [arXiv:2606.18880](https://arxiv.org/abs/2606.18880), Conjecture 1
- A. Shalev, *Applications of some zeta functions in group theory*, in *Zeta functions in algebra
  and geometry*, Contemp. Math. **480**, Amer. Math. Soc. (2009), 331–344, Conjecture 1.3.

Aner Shalev conjectured that for every prime $p$ and every $n \ge 2$ (with $p > 3$ when $n = 2$),
every element of the special linear group $\mathrm{SL}_n(\mathbb{Z}_p)$ over the $p$-adic integers
is a single commutator $XYX^{-1}Y^{-1}$.
-/

@[expose] public section

open scoped MatrixGroups
open Matrix Matrix.SpecialLinearGroup

namespace ShalevCommutator

/-- An element $A$ of a group is a *commutator* if $A = XYX^{-1}Y^{-1}$ for some $X$, $Y$. -/
def IsCommutator {G : Type*} [Group G] (A : G) : Prop :=
  ∃ X Y : G, A = X * Y * X⁻¹ * Y⁻¹

/--
**Shalev's conjecture.** For every prime $p$ and every $n \ge 2$, with $p > 3$ when $n = 2$,
every element of $\mathrm{SL}_n(\mathbb{Z}_p)$ is a commutator.
-/
@[category research open, AMS 20]
theorem shalev_commutator (p n : ℕ) [Fact p.Prime] (hn : 2 ≤ n) (h2 : n = 2 → 3 < p) :
    ∀ A : SL(n, ℤ_[p]), IsCommutator A := by
  sorry

/-- The identity is a commutator in every group. -/
@[category test, AMS 20]
theorem isCommutator_one {G : Type*} [Group G] : IsCommutator (1 : G) :=
  ⟨1, 1, by simp⟩

/-- Inverses of commutators are commutators, since $(XYX^{-1}Y^{-1})^{-1} = YXY^{-1}X^{-1}$. -/
@[category test, AMS 20]
theorem IsCommutator.inv {G : Type*} [Group G] {A : G} (hA : IsCommutator A) :
    IsCommutator A⁻¹ := by
  obtain ⟨X, Y, rfl⟩ := hA
  exact ⟨Y, X, by group⟩

/-- The matrix $\begin{pmatrix} 3 & -1 \\ 1 & 0 \end{pmatrix} \in \mathrm{SL}_2(\mathbb{Z}_5)$. -/
noncomputable def slA [Fact (Nat.Prime 5)] : SL(2, ℤ_[5]) := ⟨!![(3 : ℤ_[5]), -1; 1, 0], by simp [Matrix.det_fin_two]⟩

/-- The elementary matrix $\begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix} \in \mathrm{SL}_2(\mathbb{Z}_5)$. -/
noncomputable def slX [Fact (Nat.Prime 5)] : SL(2, ℤ_[5]) := ⟨!![(1 : ℤ_[5]), 1; 0, 1], by simp [Matrix.det_fin_two]⟩

/-- The elementary matrix $\begin{pmatrix} 1 & 0 \\ 1 & 1 \end{pmatrix} \in \mathrm{SL}_2(\mathbb{Z}_5)$. -/
noncomputable def slY [Fact (Nat.Prime 5)] : SL(2, ℤ_[5]) := ⟨!![(1 : ℤ_[5]), 0; 1, 1], by simp [Matrix.det_fin_two]⟩

/-- $\begin{pmatrix} 3 & -1 \\ 1 & 0 \end{pmatrix}$ is a commutator in
$\mathrm{SL}_2(\mathbb{Z}_5)$: it equals $XYX^{-1}Y^{-1}$ for the elementary matrices
$X = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$ and
$Y = \begin{pmatrix} 1 & 0 \\ 1 & 1 \end{pmatrix}$. -/
@[category test, AMS 20]
theorem isCommutator_sl2_padic5 [Fact (Nat.Prime 5)] : IsCommutator (slA) := by
  refine ⟨slX, slY, ?_⟩
  ext i j
  simp only [Matrix.SpecialLinearGroup.coe_mul,
    Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  fin_cases i <;> fin_cases j <;>
    simp [slA, slX, slY, Matrix.mul_apply, Fin.sum_univ_two]; norm_cast

end ShalevCommutator
