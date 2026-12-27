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

public import FormalConjecturesUtil.Attributes.Basic
public import Mathlib.GroupTheory.SemidirectProduct

/-!
# The holomorph of a group

The holomorph of a group and its natural action on the underlying set.

*References:*
* [Kourovka] E. I. Khukhro and V. D. Mazurov (eds.), *The Kourovka Notebook*, Problem 21.31.
  [arXiv:1401.0300](https://arxiv.org/abs/1401.0300v52)
-/

@[expose] public section

namespace Group

/-- The holomorph $\operatorname{Hol}(N) = N \rtimes \operatorname{Aut}(N)$ of a group $N$. -/
abbrev Hol (N : Type) [Group N] : Type := N ⋊[MonoidHom.id (MulAut N)] MulAut N

/-- The natural action of the holomorph on $N$: $(n, \alpha) \cdot x = n \, \alpha(x)$. -/
instance instSMulHol (N : Type) [Group N] : SMul (Hol N) N :=
  ⟨fun h x => h.left * h.right x⟩

/-- The holomorph acts by left multiplication after applying the automorphism. -/
@[category API, AMS 20]
lemma hol_smul_def {N : Type} [Group N] (h : Hol N) (x : N) : h • x = h.left * h.right x := rfl

/-- The natural action of the holomorph on $N$ is a group action. -/
instance instMulActionHol (N : Type) [Group N] : MulAction (Hol N) N where
  one_smul x := by
    rw [hol_smul_def]
    simp
  mul_smul h k x := by
    simp only [hol_smul_def, SemidirectProduct.mul_left, SemidirectProduct.mul_right,
      MonoidHom.id_apply, MulAut.mul_apply, map_mul, mul_assoc]

end Group
