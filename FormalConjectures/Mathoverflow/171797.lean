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
# MathOverflow 171797: Infinite fields of characteristic $2$ with indecomposable multiplicative group

Sunil Chebolu asked whether there is an infinite field $F$ of characteristic $2$ whose multiplicative
group $F^\times$ is torsion-free and indecomposable as a direct sum of abelian groups.

The comments record that an infinite field of odd characteristic cannot have an indecomposable
multiplicative group, and that an indecomposable multiplicative group of an infinite field must be
torsion-free, which forces characteristic $2$. Thus the question is equivalent to asking whether any
infinite field has an indecomposable multiplicative group. Chebolu and Lockridge conjectured that
none does, and proved this for several classes of fields, including finitely generated fields,
discrete valued fields and fields of Hahn series (arXiv:2204.10146, updated August 2026).

*References:*
- [MathOverflow 171797](https://mathoverflow.net/questions/171797), asked by
  [*Sunil*](https://mathoverflow.net/users/2841/sunil).
- [CL14] S. K. Chebolu and K. Lockridge, *When is the multiplicative group of a field
  indecomposable?*, [arXiv:1407.3481](https://arxiv.org/abs/1407.3481).
- [CL22] S. K. Chebolu and K. Lockridge, *Is there an infinite field whose multiplicative group is
  indecomposable?*, [arXiv:2204.10146](https://arxiv.org/abs/2204.10146).
-/

@[expose] public section

namespace Mathoverflow171797

/--
An abelian group is (direct-sum) decomposable when it is the internal direct sum of two nontrivial
subgroups, and indecomposable otherwise. For subgroups of an abelian group, the join is the set of
products, so `IsCompl H K` expresses that the group is the internal direct sum of `H` and `K`.
-/
def IsDirectSumIndecomposable (G : Type*) [CommGroup G] : Prop :=
  ∀ H K : Subgroup G, IsCompl H K → H = ⊥ ∨ K = ⊥

/-- The multiplicative group of a field with at least three elements is nontrivial, since it
contains $-1 \ne 1$. -/
@[category test, AMS 12 20]
theorem units_rat_ne_bot : (⊥ : Subgroup ℚˣ) ≠ ⊤ := by
  intro h
  have hmem : (-1 : ℚˣ) ∈ (⊥ : Subgroup ℚˣ) := by rw [h]; exact Subgroup.mem_top _
  rw [Subgroup.mem_bot] at hmem
  norm_num [Units.ext_iff] at hmem

/--
Is there an infinite field $F$ of characteristic $2$ whose multiplicative group $F^\times$ is
torsion-free and indecomposable as a direct sum?
-/
@[category research open, question, AMS 12 20]
theorem mathoverflow_171797 :
    ∃ (F : Type) (_ : Field F), Infinite F ∧ CharP F 2 ∧
      (∀ x : Fˣ, IsOfFinOrder x → x = 1) ∧
      IsDirectSumIndecomposable Fˣ := by
  sorry

end Mathoverflow171797
