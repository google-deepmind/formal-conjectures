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

public import Mathlib.Combinatorics.SimpleGraph.Maps

/-!
# Covering maps of graphs

A graph homomorphism `f : H →g G` is a *covering map* if it is surjective on vertices and, for
each vertex `v` of `H`, it maps the neighbours of `v` bijectively onto the neighbours of `f v`.

*References:*
- [Hl10] Hliněný, P., *20 years of Negami's planar cover conjecture*. Graphs Combin. 26 (2010),
  525-536.
-/

@[expose] public section

namespace SimpleGraph

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- `f : H →g G` is a *covering map*: it is surjective, and it maps the neighbourhood of each
vertex `v` bijectively onto the neighbourhood of `f v`. -/
def Hom.IsCovering (f : H →g G) : Prop :=
  Function.Surjective f ∧ ∀ v, Set.BijOn f (H.neighborSet v) (G.neighborSet (f v))

/-- Sanity check: the identity map is a covering map. -/
theorem Hom.isCovering_id : (Hom.id : G →g G).IsCovering :=
  ⟨Function.surjective_id, fun _ ↦ Set.bijOn_id _⟩

end SimpleGraph
