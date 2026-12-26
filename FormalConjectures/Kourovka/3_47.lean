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
# Problem 3.47

by B. I. Plotkin

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 3.47.
-/

@[expose] public section

namespace Kourovka.«3.47»

/-- A group is locally nilpotent if every finitely generated subgroup is nilpotent. -/
def IsLocallyNilpotent (G : Type*) [Group G] : Prop :=
  ∀ H : Subgroup G, H.FG → Group.IsNilpotent H

/--
(A. I. Maltsev). Is every locally nilpotent group a homomorphic image of some torsion-free
locally nilpotent group?

An affirmative answer is known for periodic groups (E. M. Levich, A. I. Tokarenko, Siberian
Math. J., 11 (1970), 1033–1034) and for countable groups (N. S. Romanovskiĭ, Preprint, 1969).
-/
@[category research open, question, AMS 20]
theorem kourovka_3_47 :
    ∀ (G : Type) [Group G], IsLocallyNilpotent G →
      ∃ (H : Type) (_ : Group H), IsLocallyNilpotent H ∧ Monoid.IsTorsionFree H ∧
        ∃ φ : H →* G, Function.Surjective φ := by
  sorry

/-- Every nilpotent group is locally nilpotent. -/
@[category test, AMS 20]
theorem isLocallyNilpotent_of_isNilpotent (G : Type*) [Group G] [Group.IsNilpotent G] :
    IsLocallyNilpotent G := by
  intro H _
  infer_instance

/-- The assertion holds for every torsion-free locally nilpotent group, via the identity map. -/
@[category test, AMS 20]
theorem kourovka_3_47_of_torsionFree (G : Type) [Group G] (hG : IsLocallyNilpotent G)
    (hT : Monoid.IsTorsionFree G) :
    ∃ (H : Type) (_ : Group H), IsLocallyNilpotent H ∧ Monoid.IsTorsionFree H ∧
      ∃ φ : H →* G, Function.Surjective φ :=
  ⟨G, inferInstance, hG, hT, MonoidHom.id G, Function.surjective_id⟩

end Kourovka.«3.47»
