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
# Intersecting subsets in quasiprimitive permutation groups

Let `G ≤ Sym(Ω)` be a finite transitive permutation group. A subset `S ⊆ G` is *intersecting* if
`x y⁻¹` fixes a point of `Ω` for all `x, y ∈ S`. Point stabilizers and their cosets are
intersecting, and by a result of Meagher, Spiga and Tiep every intersecting set of a 2-transitive
group has size at most `|G_ω|`. For quasiprimitive groups the size of an intersecting set can be
arbitrarily larger than `|G_ω|`. The authors conjecture that it is at most `O(|G_ω| |Ω|^{1/2})`,
and prove the bound with constant `√2 / 2` for the quasiprimitive actions of the Suzuki groups.

*Reference:* [Intersecting subsets in finite permutation groups](https://arxiv.org/abs/2403.17783)

**Intersecting subsets in finite permutation groups**
by *CaiHeng Li, Venkata Raghu Tej Pantangi, Shujiao Song, Yilin Xie*
-/

@[expose] public section

namespace Arxiv.«2403.17783»

variable (Ω : Type) [Finite Ω]

/-- A permutation group `G ≤ Sym(Ω)` is *quasiprimitive* if it is transitive and every nontrivial
normal subgroup of `G` is transitive on `Ω`. -/
def IsQuasiprimitive (G : Subgroup (Equiv.Perm Ω)) : Prop :=
  MulAction.IsPretransitive G Ω ∧
    ∀ N : Subgroup G, N.Normal → N ≠ ⊥ → MulAction.IsPretransitive N Ω

/-- A subset `S` of a permutation group `G ≤ Sym(Ω)` is *intersecting* if `x y⁻¹` fixes a point
of `Ω` for all `x, y ∈ S`. -/
def IsIntersecting (G : Subgroup (Equiv.Perm Ω)) (S : Set G) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∃ ω : Ω, ((x * y⁻¹ : G) : Equiv.Perm Ω) ω = ω

variable {Ω}

/-- **Conjecture of Li, Pantangi, Song and Xie**: there is an absolute constant `C` such that for
every quasiprimitive permutation group `G ≤ Sym(Ω)`, every intersecting subset `S` of `G` has size
at most `C |G_ω| |Ω|^{1/2}`. -/
@[category research open, AMS 5 20]
theorem quasiprimitive_intersecting_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (Ω : Type) [Finite Ω] [Nonempty Ω] (G : Subgroup (Equiv.Perm Ω)),
      IsQuasiprimitive Ω G → ∀ S : Set G, IsIntersecting Ω G S → ∀ ω : Ω,
        (S.ncard : ℝ) ≤ C * Nat.card (MulAction.stabilizer G ω) * Real.sqrt (Nat.card Ω) := by
  sorry

end Arxiv.«2403.17783»
