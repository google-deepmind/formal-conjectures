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
# Problem 17.115

by J. Wiegold

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300), Problem 17.115.

A group is *locally free* if every finitely generated subgroup is a free group.
The *Frattini subgroup* $\Phi(G)$ of a group $G$ is the intersection of all maximal proper
subgroups of $G$ (and equals $G$ if $G$ has no maximal proper subgroups). Note that the
non-abelian hypothesis is essential: the additive group $\mathbb{Q}$ is abelian and locally free,
yet has no maximal subgroups, so $\Phi(\mathbb{Q}) = \mathbb{Q} \neq 0$.
-/

@[expose] public section

namespace Kourovka.«17.115»

open Subgroup

/-- A group `G` is *locally free* if every finitely generated subgroup of `G` is a free group
(necessarily of finite rank, since a free group on an infinite basis is not finitely generated). -/
def IsLocallyFree (G : Type) [Group G] : Prop :=
  ∀ H : Subgroup G, H.FG → ∃ n : ℕ, Nonempty (H ≃* FreeGroup (Fin n))

/-- The Frattini subgroup of `G` is the intersection of all maximal proper subgroups of `G`
(and equals `⊤` if `G` has no maximal proper subgroups). -/
def frattiniSubgroup (G : Type) [Group G] : Subgroup G :=
  sInf {M : Subgroup G | IsCoatom M}

/-- Membership in the Frattini subgroup is equivalent to lying in every maximal proper subgroup. -/
@[category test, AMS 20]
lemma mem_frattiniSubgroup_iff {G : Type} [Group G] (g : G) :
    g ∈ frattiniSubgroup G ↔ ∀ M : Subgroup G, IsCoatom M → g ∈ M := by
  rw [frattiniSubgroup, mem_sInf]
  rfl

/-- If `G` has no maximal proper subgroups, its Frattini subgroup is the whole group `⊤`. -/
@[category test, AMS 20]
lemma frattiniSubgroup_eq_top_of_no_coatom {G : Type} [Group G]
    (h : ∀ M : Subgroup G, ¬ IsCoatom M) :
    frattiniSubgroup G = ⊤ := by
  rw [frattiniSubgroup, sInf_eq_top]
  intro M hM
  exact False.elim (h M hM)

/-- The Frattini subgroup of a subsingleton (trivial) group is trivial. -/
@[category test, AMS 20]
lemma frattiniSubgroup_subsingleton {G : Type} [Group G] [Subsingleton G] :
    frattiniSubgroup G = ⊥ :=
  Subsingleton.elim _ _

/-- A subsingleton (trivial) group is locally free (every subgroup is isomorphic to the free
group on `Fin 0`). -/
@[category test, AMS 20]
lemma isLocallyFree_subsingleton {G : Type} [Group G] [Subsingleton G] :
    IsLocallyFree G := by
  intro H _
  refine ⟨0, ⟨?_⟩⟩
  have hfree : ∀ x : FreeGroup (Fin 0), x = 1 := fun x =>
    FreeGroup.induction_on x rfl (fun a => a.elim0) (fun a => a.elim0)
      (fun _ _ hx hy => by simp [hx, hy])
  exact
    { toFun := fun _ => 1
      invFun := fun _ => 1
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun y => (hfree y).symm
      map_mul' := fun _ _ => by simp }

/-- The Frattini subgroup is contained in every maximal proper subgroup. -/
@[category test, AMS 20]
lemma frattiniSubgroup_le_of_isCoatom {G : Type} [Group G] (M : Subgroup G) (hM : IsCoatom M) :
    frattiniSubgroup G ≤ M :=
  sInf_le hM

/--
Can a locally free non-abelian group have non-trivial Frattini subgroup?
-/
@[category research open, question, AMS 20]
theorem kourovka_17_115 :
    ∃ (G : Type) (_ : Group G),
      IsLocallyFree G ∧ (∃ a b : G, a * b ≠ b * a) ∧ frattiniSubgroup G ≠ ⊥ := by
  sorry

end Kourovka.«17.115»
