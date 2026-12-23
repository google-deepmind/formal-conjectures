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
# Problem 15.73

by P. P. Pálfy

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 15.73.
-/

@[expose] public section

namespace Kourovka.«15.73»

/--
Is it true that for every finite lattice $L$ there exists a finite group $G$ and a subgroup
$H \leqslant G$ such that the interval $\operatorname{Int}(H; G)$ in the subgroup lattice of $G$ is
isomorphic to $L$? (Probably not.)

The interval $\operatorname{Int}(H; G)$ is the set of subgroups $K$ with $H \leqslant K \leqslant G$,
ordered by inclusion, i.e. `Set.Icc H ⊤` in `Subgroup G`.
-/
@[category research open, question, AMS 6 20]
theorem kourovka_15_73 :
    ∀ (L : Type) (_ : Lattice L), Finite L →
      ∃ (G : Type) (_ : Group G) (_ : Finite G) (H : Subgroup G),
        Nonempty (Set.Icc H (⊤ : Subgroup G) ≃o L) := by
  sorry

/--
Sanity check: the one-element lattice `PUnit` is the interval $\operatorname{Int}(G; G)$ of the
trivial group.
-/
@[category test, AMS 6 20]
theorem punit_interval :
    ∃ (G : Type) (_ : Group G) (_ : Finite G) (H : Subgroup G),
      Nonempty (Set.Icc H (⊤ : Subgroup G) ≃o PUnit) := by
  refine ⟨PUnit, inferInstance, inferInstance, ⊤, ⟨?_⟩⟩
  have h : ∀ K : Set.Icc (⊤ : Subgroup PUnit) ⊤, K.1 = ⊤ := fun K ↦
    le_antisymm K.2.2 K.2.1
  exact
    { toFun := fun _ ↦ PUnit.unit
      invFun := fun _ ↦ ⟨⊤, le_rfl, le_rfl⟩
      left_inv := fun K ↦ Subtype.ext (h K).symm
      right_inv := fun u ↦ rfl
      map_rel_iff' := by
        intro a b
        constructor
        · intro _
          show a.1 ≤ b.1
          rw [h a, h b]
        · intro _
          exact trivial }

end Kourovka.«15.73»
