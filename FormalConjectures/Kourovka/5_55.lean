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
# Problem 5.55

by J. Wiegold

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 5.55.
-/

@[expose] public section

namespace Kourovka.«5.55»

open CategoryTheory

/-- The Schur multiplier $M(G) = H_2(G, \mathbb{Z})$ of a group $G$. -/
noncomputable abbrev schurMultiplier (G : Type) [Group G] : Type :=
  groupHomology (Rep.trivial ℤ G ℤ) 2

/--
Find a finite $p$-group that cannot be embedded in a finite $p$-group with trivial multiplicator.
Notice that every finite group can be embedded in a group with trivial multiplicator.

We ask whether such a finite $p$-group exists for some prime $p$. The ambient group with trivial
multiplicator is required to be a finite $p$-group for the same prime $p$.
-/
@[category research open, question, AMS 20]
theorem kourovka_5_55 :
    ∃ p : ℕ, p.Prime ∧
      ∃ (G : Type) (_ : Group G), Finite G ∧ IsPGroup p G ∧
        ∀ (H : Type) [Group H], Finite H → IsPGroup p H →
          Subsingleton (schurMultiplier H) →
            ¬ ∃ f : G →* H, Function.Injective f := by
  sorry

/-- Every finite $p$-group with trivial Schur multiplier embeds into such a group, namely itself. -/
@[category test, AMS 20]
theorem embeds_self (p : ℕ) (G : Type) [Group G] (hfin : Finite G) (hp : IsPGroup p G)
    (hM : Subsingleton (schurMultiplier G)) :
    ∃ (H : Type) (_ : Group H), Finite H ∧ IsPGroup p H ∧
      Subsingleton (schurMultiplier H) ∧ ∃ f : G →* H, Function.Injective f :=
  ⟨G, inferInstance, hfin, hp, hM, MonoidHom.id G, Function.injective_id⟩

end Kourovka.«5.55»
