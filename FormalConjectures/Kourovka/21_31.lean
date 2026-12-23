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
# Problem 21.31

by N. Byott

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 21.31.

The holomorph $\operatorname{Hol}(N)$ of a group $N$ is the semidirect product
$N \rtimes \operatorname{Aut}(N)$. It acts on the set $N$ by
$(n, \alpha) \cdot x = n \, \alpha(x)$.
-/

@[expose] public section

namespace Kourovka.«21.31»

/-- The holomorph $\operatorname{Hol}(N) = N \rtimes \operatorname{Aut}(N)$ of a group $N$. -/
abbrev Hol (N : Type) [Group N] : Type := N ⋊[MonoidHom.id (MulAut N)] MulAut N

/-- The natural action of the holomorph on $N$: $(n, \alpha) \cdot x = n \, \alpha(x)$. -/
instance instSMulHol (N : Type) [Group N] : SMul (Hol N) N :=
  ⟨fun h x => h.left * h.right x⟩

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

/--
A subgroup $R$ of $\operatorname{Hol}(N)$ is regular if it acts regularly on the set $N$: for all
$x, y \in N$ there is exactly one $r \in R$ with $r \cdot x = y$.
-/
def IsRegular {N : Type} [Group N] (R : Subgroup (Hol N)) : Prop :=
  ∀ x y : N, ∃! r : R, (r : Hol N) • x = y

/-- The image of $N$ in its holomorph, the subgroup of left translations. -/
def leftTranslations (N : Type) [Group N] : Subgroup (Hol N) :=
  (SemidirectProduct.inl : N →* Hol N).range

/-- The subgroup of left translations acts regularly on $N$. -/
@[category test, AMS 20]
theorem isRegular_leftTranslations (N : Type) [Group N] : IsRegular (leftTranslations N) := by
  intro x y
  refine ⟨⟨SemidirectProduct.inl (y * x⁻¹), ⟨y * x⁻¹, rfl⟩⟩, ?_, ?_⟩
  · show (SemidirectProduct.inl (y * x⁻¹) : Hol N) • x = y
    rw [hol_smul_def]
    simp
  · rintro ⟨r, n, rfl⟩ hr
    have hr' : (SemidirectProduct.inl n : Hol N) • x = y := hr
    rw [hol_smul_def] at hr'
    simp only [SemidirectProduct.left_inl, SemidirectProduct.right_inl, MulAut.one_apply] at hr'
    apply Subtype.ext
    show (SemidirectProduct.inl n : Hol N) = SemidirectProduct.inl (y * x⁻¹)
    rw [← hr', mul_inv_cancel_right]

/-- The subgroup of left translations is isomorphic to $N$. -/
@[category test, AMS 20]
theorem leftTranslations_equiv (N : Type) [Group N] : Nonempty (N ≃* leftTranslations N) :=
  ⟨MonoidHom.ofInjective (SemidirectProduct.inl_injective (φ := MonoidHom.id (MulAut N)))⟩

/--
Conjecture: If $N$ is a finite soluble group, then any regular subgroup in the holomorph
$\operatorname{Hol}(N)$ of $N$ is also soluble.

This question is studied, in a more general form, in (N. P. Byott, On insoluble
transitive subgroups in the holomorph of a finite soluble group,
[arXiv:2205.13464](https://arxiv.org/abs/2205.13464)).
-/
@[category research open, AMS 20]
theorem kourovka_21_31 :
    ∀ (N : Type) (_ : Group N) (_ : Finite N), Group.IsSolvable N →
      ∀ R : Subgroup (Hol N), IsRegular R → Group.IsSolvable R := by
  sorry

end Kourovka.«21.31»
