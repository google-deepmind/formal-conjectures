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
- A. Stasinski, *Commutators in $\mathrm{SL}_2$ over local rings*,
  [arXiv:1607.07205](https://arxiv.org/pdf/1607.07205), Proposition 6.2.

Aner Shalev conjectured that for every prime $p$ and every $n \ge 2$ (with $p > 3$ when $n = 2$),
every element of the special linear group $\mathrm{SL}_n(\mathbb{Z}_p)$ over the $p$-adic integers
is a single commutator $XYX^{-1}Y^{-1}$. The $n = 2$ case was proved by Stasinski (Proposition 6.2
of [arXiv:1607.07205](https://arxiv.org/pdf/1607.07205)); the general conjecture for $n \ge 3$
remains open.
-/

@[expose] public section

open scoped MatrixGroups
open Matrix Matrix.SpecialLinearGroup

namespace ShalevCommutator

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/--
**Shalev's conjecture.** For every prime $p$ and every $n \ge 2$, with $p > 3$ when $n = 2$,
every element of $\mathrm{SL}_n(\mathbb{Z}_p)$ is a commutator.
-/
@[category research open, AMS 20]
theorem shalev_commutator (p n : ℕ) [Fact p.Prime] (hn : 2 ≤ n) (h2 : n = 2 → 3 < p) :
    ∀ A : SL(n, ℤ_[p]), A ∈ commutatorSet (SL(n, ℤ_[p])) := by
  sorry

/-- The matrix $\begin{pmatrix} 3 & -1 \\ 1 & 0 \end{pmatrix} \in \mathrm{SL}_2(\mathbb{Z}_5)$. -/
noncomputable def slA : SL(2, ℤ_[5]) := ⟨!![(3 : ℤ_[5]), -1; 1, 0], by simp [Matrix.det_fin_two]⟩

/-- The elementary matrix $\begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix} \in \mathrm{SL}_2(\mathbb{Z}_5)$. -/
noncomputable def slX : SL(2, ℤ_[5]) := ⟨!![(1 : ℤ_[5]), 1; 0, 1], by simp [Matrix.det_fin_two]⟩

/-- The elementary matrix $\begin{pmatrix} 1 & 0 \\ 1 & 1 \end{pmatrix} \in \mathrm{SL}_2(\mathbb{Z}_5)$. -/
noncomputable def slY : SL(2, ℤ_[5]) := ⟨!![(1 : ℤ_[5]), 0; 1, 1], by simp [Matrix.det_fin_two]⟩

/-- $\begin{pmatrix} 3 & -1 \\ 1 & 0 \end{pmatrix}$ is a commutator in
$\mathrm{SL}_2(\mathbb{Z}_5)$: it equals $XYX^{-1}Y^{-1}$ for the elementary matrices
$X = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$ and
$Y = \begin{pmatrix} 1 & 0 \\ 1 & 1 \end{pmatrix}$. -/
@[category test, AMS 20]
theorem isCommutator_sl2_padic5 :
    slA ∈ commutatorSet (SL(2, ℤ_[5])) := by
  rw [mem_commutatorSet_iff]
  refine ⟨slX, slY, ?_⟩
  ext i j
  simp only [commutatorElement_def, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  fin_cases i <;> fin_cases j <;>
    simp [slA, slX, slY, Matrix.mul_apply, Fin.sum_univ_two]; norm_cast

end ShalevCommutator
