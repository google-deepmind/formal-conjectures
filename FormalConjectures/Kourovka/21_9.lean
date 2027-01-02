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
# Problem 21.9

by Y. Barnea

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 21.9.
-/

@[expose] public section

namespace Kourovka.«21.9»

/--
Let $F$ be a non-abelian free pro-$p$ group of finite rank. Can one find a finite collection
$U_1, \ldots, U_n$ of open subgroups of $F$ including $F$ itself such that the only subgroup of
$F$ which is contained in $U_i$ and is characteristic in $U_i$ for every $i$ is the trivial
subgroup?

A subgroup $H$ of $U_i$ is characteristic in $U_i$ if every automorphism of $U_i$ maps $H$ into
itself. Since finitely generated pro-$p$ groups are strongly complete, the abstract and the
continuous automorphisms of the open subgroup $U_i$ coincide.
-/
@[category research open, question, AMS 20 22]
theorem kourovka_21_9 :
    ∀ (p : ℕ), p.Prime →
      ∀ (F : Type) (_ : Group F) (_ : TopologicalSpace F) (_ : IsTopologicalGroup F),
        ProPGroup.IsFreeProPOfFiniteRank p F → ¬ IsMulCommutative F →
          ∃ U : Finset (Subgroup F), (⊤ : Subgroup F) ∈ U ∧
            (∀ Uᵢ ∈ U, IsOpen (Uᵢ : Set F)) ∧
            ∀ H : Subgroup F, (∀ Uᵢ ∈ U, H ≤ Uᵢ ∧
              ∀ φ : MulAut Uᵢ, ∀ h ∈ H.subgroupOf Uᵢ,
                φ h ∈ H.subgroupOf Uᵢ) → H = ⊥ := by
  sorry

/-- A subgroup contained in an open subgroup $U_i$ and characteristic in it is contained in
$U_i$. -/
@[category test, AMS 20]
theorem le_of_le_and_characteristic {F : Type*} [Group F] {H Uᵢ : Subgroup F}
    (h : H ≤ Uᵢ ∧ ∀ φ : MulAut Uᵢ, ∀ h ∈ H.subgroupOf Uᵢ,
      φ h ∈ H.subgroupOf Uᵢ) : H ≤ Uᵢ :=
  h.1

end Kourovka.«21.9»
