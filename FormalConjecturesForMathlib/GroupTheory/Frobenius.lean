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

public import Mathlib.GroupTheory.OrderOfElement

@[expose] public section

/-!
# Frobenius groups and saturation by finite Frobenius groups

Shared predicates for Kourovka Problems 20.94 and 20.95: `IsFrobeniusGroup` (Problem 6.53),
`IsSaturatedWithFiniteFrobenius` (Problem 14.101), and `IsPeriodic`.

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problems 6.53, 14.101, 20.94
  and 20.95.
-/

/--
A group $G$ is a *Frobenius group* (Kourovka Problem 6.53) if it decomposes as a semidirect product
$G = F 
times H$ of nontrivial subgroups $F 	rianglelefteq G$ (the Frobenius kernel) and
$H leqslant G$ (the Frobenius complement) such that $H cap H^g = 1$ for all $g in G setminus H$
and $F setminus {1} = G setminus igcup_{g in G} H^g$.
-/
def IsFrobeniusGroup (G : Type*) [Group G] : Prop :=
  ∃ (F H : Subgroup G),
    F.Normal ∧ F ≠ ⊥ ∧ H ≠ ⊥ ∧ F ⊔ H = ⊤ ∧ F ⊓ H = ⊥ ∧
    (∀ g : G, g ∉ H → ∀ x ∈ H, g * x * g⁻¹ ∈ H → x = 1) ∧
    (∀ x : G, x ≠ 1 → (x ∈ F ↔ ∀ g : G, g * x * g⁻¹ ∉ H))

/--
A group $G$ is *saturated with finite Frobenius groups* (Kourovka Problem 14.101) if every finite
subgroup $K leqslant G$ is contained in a finite subgroup $L leqslant G$ that is a Frobenius
group.
-/
def IsSaturatedWithFiniteFrobenius (G : Type*) [Group G] : Prop :=
  ∀ K : Subgroup G, Finite K → ∃ L : Subgroup G, K ≤ L ∧ Finite L ∧ IsFrobeniusGroup L

/-- A group $G$ is *periodic* if every element of $G$ has finite order. -/
def IsPeriodic (G : Type*) [Group G] : Prop :=
  ∀ g : G, IsOfFinOrder g
