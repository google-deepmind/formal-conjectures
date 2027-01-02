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
# Problem 14.47

by S. F. Kamornikov, A. N. Skiba

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 14.47.
-/

@[expose] public section

namespace Kourovka.«14.47»

/-- A *soluble Fitting class* is a Fitting class consisting entirely of soluble groups. -/
def IsSolubleFittingClass (F : Set FiniteGrp.{0}) : Prop :=
  IsFittingClass F ∧ ∀ G ∈ F, Group.IsSolvable G

/--
Is the lattice of all soluble Fitting classes of finite groups modular?

The meet of two Fitting classes is their intersection, and the join is the Fitting class generated
by their union. The lattice is modular if $X \subseteq Z$ implies
$(X \vee Y) \cap Z = X \vee (Y \cap Z)$.
-/
@[category research open, question, AMS 20]
theorem kourovka_14_47 :
    ∀ X Y Z : Set FiniteGrp.{0},
      IsSolubleFittingClass X → IsSolubleFittingClass Y → IsSolubleFittingClass Z →
      X ⊆ Z →
        generated (X ∪ Y) ∩ Z = generated (X ∪ (Y ∩ Z)) := by
  sorry

/-- The join of two classes contains both of them. -/
@[category test, AMS 20]
theorem union_subset_generated (X Y : Set FiniteGrp.{0}) : X ∪ Y ⊆ generated (X ∪ Y) := by
  intro G hG F _ hF
  exact hF hG

end Kourovka.«14.47»
