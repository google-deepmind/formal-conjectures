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
# Stability of hyperbolic groups, virtually free groups, and $SL_2(\mathbb{Z})$

Kourovka Notebook Problem 20.91 asks three questions about model-theoretic stability of groups.

A group $G$ is stable if, for every first-order formula $\varphi(\bar x,\bar y)$ in the language
of groups, there is a bound on the length of sequences of tuples $(a_i)$ and $(b_i)$ such that
$G\models\varphi(a_i,b_j)$ if and only if $i<j$. The equivalent half-graph bound
$G\models\varphi(a_i,b_j)$ if and only if $i\le j$ is `FirstOrder.Language.IsStableStructure`.
Sela proved that every torsion-free hyperbolic group is stable. A group is hyperbolic if it is
finitely generated and Gromov hyperbolic for the word metric of some finite generating family.
A group is virtually free if it has a free subgroup of finite index.
The December 2026 Kourovka Notebook lists Problem 20.91 with no solution comment.

*References:*
- [Kou26] The Kourovka Notebook, 21st edition, 2026. arXiv:1401.0300. Problem 20.91.
- Z. Sela, *Diophantine geometry over groups VIII: Stability*, Ann. of Math. **177** (2013),
  787--868.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace StableHyperbolicGroups

/-- Function symbols of the first-order language of groups $\{\cdot,{}^{-1},1\}$. -/
inductive groupFunc : ℕ → Type
  | mul : groupFunc 2
  | inv : groupFunc 1
  | one : groupFunc 0
  deriving DecidableEq

/-- The first-order language of groups. -/
def Language.group : Language :=
  { Functions := groupFunc
    Relations := fun _ => Empty }

/-- The language of groups interpreted by the multiplication, inversion, and identity of `G`. -/
instance instGroupStructure (G : Type*) [Group G] : Language.group.Structure G where
  funMap := fun {_} f =>
    match f with
    | .mul => fun x => x 0 * x 1
    | .inv => fun x => (x 0)⁻¹
    | .one => fun _ => 1
  RelMap := fun {_} r => Empty.elim r

/-- A group is stable if its first-order structure in the language of groups is stable:
every partitioned formula admits a finite bound on half-graph ladders. -/
def IsStableGroup (G : Type*) [Group G] : Prop :=
  Language.group.IsStableStructure G

/-- A group is virtually free if it has a free subgroup of finite index. -/
def IsVirtuallyFree (G : Type*) [Group G] : Prop :=
  ∃ H : Subgroup G, H.FiniteIndex ∧ IsFreeGroup H

/-- Every finite group is stable. -/
@[category test, AMS 3 20]
theorem isStableGroup_of_finite (G : Type*) [Group G] [Finite G] : IsStableGroup G :=
  Language.isStableStructure_of_finite Language.group G

/-- Every finite group is hyperbolic. -/
@[category test, AMS 3 20]
theorem isHyperbolic_of_finite (G : Type*) [Group G] [Finite G] : Group.IsHyperbolic G :=
  inferInstance

/-- Every free group is virtually free. -/
@[category test, AMS 3 20]
theorem isVirtuallyFree_of_isFreeGroup (G : Type*) [Group G] [IsFreeGroup G] :
    IsVirtuallyFree G :=
  ⟨⊤, inferInstance, IsFreeGroup.ofMulEquiv Subgroup.topEquiv.symm⟩

/-- Every finite group is virtually free. -/
@[category test, AMS 3 20]
theorem isVirtuallyFree_of_finite (G : Type*) [Group G] [Finite G] : IsVirtuallyFree G := by
  refine ⟨⊥, inferInstance, IsFreeGroup.ofMulEquiv (G := FreeGroup Empty) ?_⟩
  exact
    { toFun := fun _ => 1
      invFun := fun _ => 1
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun _ => Subsingleton.elim _ _
      map_mul' := fun _ _ => Subsingleton.elim _ _ }

/-- Stability of a group is invariant under group isomorphism. -/
@[category test, AMS 3 20]
theorem isStableGroup_of_mulEquiv {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) (hG : IsStableGroup G) : IsStableGroup H := by
  intro m k φ
  obtain ⟨n, hn⟩ := hG m k φ
  refine ⟨n, ?_⟩
  rintro ⟨a, b, hab⟩
  refine hn ⟨fun i => e.symm ∘ a i, fun j => e.symm ∘ b j, fun i j => ?_⟩
  let eL : Language.group.Equiv G H :=
    { e with
      map_fun' := fun {_} f x => by
        cases f <;> simp [Structure.funMap, e.map_mul, e.map_inv]
      map_rel' := fun {_} r _ => Empty.elim r }
  have hcomp :
      Sum.elim (e.symm ∘ a i) (e.symm ∘ b j) = eL.symm ∘ Sum.elim (a i) (b j) := by
    ext x
    cases x <;> rfl
  rw [hcomp, StrongHomClass.realize_formula eL.symm]
  exact hab i j

/-- **Kourovka Notebook Problem 20.91(a).** Is there a non-stable hyperbolic group? -/
@[category research open, question, AMS 3 20]
theorem kourovka_20_91_a :
    ∃ (G : Type) (_ : Group G), Group.IsHyperbolic G ∧ ¬ IsStableGroup G := by
  sorry

/-- **Kourovka Notebook Problem 20.91(b).** Is there a non-stable virtually free group? -/
@[category research open, question, AMS 3 20]
theorem kourovka_20_91_b :
    ∃ (G : Type) (_ : Group G), IsVirtuallyFree G ∧ ¬ IsStableGroup G := by
  sorry

/-- **Kourovka Notebook Problem 20.91(c).** Is $SL_2(\mathbb{Z})$ non-stable? -/
@[category research open, question, AMS 3 20]
theorem kourovka_20_91_c :
    ¬ IsStableGroup (Matrix.SpecialLinearGroup (Fin 2) ℤ) := by
  sorry

end StableHyperbolicGroups
