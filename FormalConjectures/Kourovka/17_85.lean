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
# Problem 17.85

by R. Mikhailov

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 17.85.
-/

@[expose] public section

namespace Kourovka.«17.85»

/-- A class of groups, represented by a predicate on groups. -/
abbrev GroupClass := ∀ (G : Type) [Group G], Prop

/-- A class of groups is a *variety* if it consists of all groups satisfying some fixed set of
identities, written as words in countably many variables. -/
def IsVariety (V : GroupClass) : Prop :=
  ∃ W : Set (FreeGroup ℕ), ∀ (G : Type) [Group G],
    V G ↔ ∀ w ∈ W, ∀ f : FreeGroup ℕ →* G, f w = 1

/-- The group $H$ is a free group in the variety $V$ on a set $X$ of generators: it belongs to
$V$, and every map from $X$ to a group in $V$ extends uniquely to a homomorphism from $H$. -/
def IsFreeInVariety (V : GroupClass) (H : Type) [Group H] : Prop :=
  V H ∧ ∃ (X : Type) (ι : X → H),
    ∀ (K : Type) [Group K], V K → ∀ f : X → K,
      ∃! φ : H →* K, ∀ x : X, φ (ι x) = f x

/-- The integral homology group $H_n(G, \mathbb{Z})$. -/
noncomputable abbrev integralHomology (G : Type) [Group G] (n : ℕ) :=
  groupHomology (Rep.trivial ℤ G ℤ) n

/--
Let $V$ be a variety of groups such that any free group in $V$ has torsion-free integral homology
groups in all dimensions. Is it true that $V$ is abelian?

Free metabelian groups may have $2$-torsion in the second homology groups, and free nilpotent
groups of class $2$ may have $3$-torsion in the fourth homology groups.
-/
@[category research open, question, AMS 20]
theorem kourovka_17_85 :
    ∀ V : GroupClass, IsVariety V →
      (∀ (H : Type) (_ : Group H), IsFreeInVariety V H →
        ∀ (n : ℕ) (x : integralHomology H n), IsOfFinAddOrder x → x = 0) →
      ∀ (G : Type) (_ : Group G), V G → ∀ x y : G, x * y = y * x := by
  sorry

/-- The class of all groups is a variety. -/
@[category test, AMS 20]
theorem isVariety_all : IsVariety (fun _ _ => True) := by
  exact ⟨∅, fun _ _ => by simp⟩

end Kourovka.«17.85»
