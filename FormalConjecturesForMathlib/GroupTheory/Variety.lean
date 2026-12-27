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

public import Mathlib.GroupTheory.FreeGroup.Basic

@[expose] public section

/-!
# Varieties of groups

A *variety* of groups is a class of groups defined by a set of identities (laws), written as words
in countably many variables. This file provides two equivalent representations:

* `GroupClass` and `IsVariety`: a class of groups, given as a predicate on groups, is a variety
  if it consists exactly of the groups satisfying some fixed set of identities;
* `consequences`, `Variety` and `IsSubvariety`: a variety represented by the complete
  (consequence-closed) set of identities that hold in it.

The model class of a closed identity set is a variety in the first sense, and reverse inclusion of
closed identity sets corresponds to inclusion of their model classes.

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52)
-/

/-- A class of groups, represented by a predicate on groups. -/
abbrev GroupClass := ∀ (G : Type) [Group G], Prop

/--
A class of groups is a *variety* if it consists of all groups satisfying some fixed set of
identities, written as words in countably many variables.
-/
def IsVariety (V : GroupClass) : Prop :=
  ∃ W : Set (FreeGroup ℕ), ∀ (G : Type) [Group G],
    V G ↔ ∀ w ∈ W, ∀ f : FreeGroup ℕ →* G, f w = 1

/-- $H$ is a free group in the variety $V$ on some set of generators. -/
def IsFreeInVariety (V : GroupClass) (H : Type) [Group H] : Prop :=
  V H ∧ ∃ (X : Type) (ι : X → H),
    ∀ (K : Type) [Group K], V K → ∀ f : X → K,
      ∃! φ : H →* K, ∀ x : X, φ (ι x) = f x

/-- The identities satisfied by every group that satisfies all identities in $W$. It suffices to
consider groups in $\mathrm{Type}$, since the relatively free group on countably many generators
detects every identity. -/
def consequences (W : Set (FreeGroup ℕ)) : Set (FreeGroup ℕ) :=
  {w | ∀ (G : Type) [Group G],
    (∀ v ∈ W, ∀ f : FreeGroup ℕ →* G, f v = 1) →
      ∀ f : FreeGroup ℕ →* G, f w = 1}

/-- A variety of groups, represented by the complete set of identities that hold in it. -/
def Variety := {W : Set (FreeGroup ℕ) // consequences W = W}

/-- The variety $A$ is a subvariety of the variety $B$: every identity of $B$ holds in $A$. -/
def IsSubvariety (A B : Variety) : Prop := B.1 ⊆ A.1
