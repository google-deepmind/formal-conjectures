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
# Problem 18.56

by G. Cutolo

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 18.56.
-/

@[expose] public section

namespace Kourovka.«18.56»

/--
Let $G$ be a finite $2$-group, of order greater than $2$, such that $|H/H_G| \leqslant 2$ for all
$H \leqslant G$, where $H_G$ denotes the largest normal subgroup of $G$ contained in $H$. Must $G$
have an abelian subgroup of index $4$?

Here $H_G$ is the normal core `H.normalCore` of $H$, and $|H/H_G|$ is the relative index
`H.normalCore.relIndex H`.

This was answered affirmatively by Bettina Wilkens, [*More on core-2
2-groups*](https://doi.org/10.1515/jgth-2016-0035), J. Group Theory 20 (2017), 193–225.
-/
@[category research solved, question, AMS 20]
theorem kourovka_18_56 :
    ∀ (G : Type) (_ : Group G), Finite G → IsPGroup 2 G → 2 < Nat.card G →
      (∀ H : Subgroup G, H.normalCore.relIndex H ≤ 2) →
        ∃ A : Subgroup G, IsMulCommutative A ∧ A.index = 4 := by
  sorry

/-- In an abelian group every subgroup is normal, so it equals its normal core. -/
@[category test, AMS 20]
theorem relIndex_normalCore_of_comm {G : Type} [CommGroup G] (H : Subgroup G) :
    H.normalCore.relIndex H = 1 := by
  rw [Subgroup.normalCore_eq_self]
  exact Subgroup.relIndex_self H

/--
Sanity check: the cyclic group of order $4$ satisfies the hypotheses of Problem 18.56, and its
trivial subgroup is an abelian subgroup of index $4$.
-/
@[category test, AMS 20]
theorem cyclic_four :
    IsPGroup 2 (Multiplicative (ZMod 4)) ∧ 2 < Nat.card (Multiplicative (ZMod 4)) ∧
      (∀ H : Subgroup (Multiplicative (ZMod 4)), H.normalCore.relIndex H ≤ 2) ∧
        ∃ A : Subgroup (Multiplicative (ZMod 4)), IsMulCommutative A ∧ A.index = 4 := by
  have hcard : Nat.card (Multiplicative (ZMod 4)) = 4 := by
    rw [Nat.card_eq_fintype_card]; rfl
  refine ⟨IsPGroup.of_card (n := 2) (by rw [hcard]; norm_num), by omega, fun H ↦ ?_, ⊥, ?_, ?_⟩
  · rw [relIndex_normalCore_of_comm]; norm_num
  · infer_instance
  · rw [Subgroup.index_bot, hcard]

end Kourovka.«18.56»
