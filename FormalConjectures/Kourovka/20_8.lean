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
# Problem 20.8

by G. M. Bergman

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 20.8.
-/

@[expose] public section

namespace Kourovka.«20.8»

/--
(G. M. Bergman). Suppose $K < H < F$ are free groups of finite rank such that
$\operatorname{rank}(H) < \operatorname{rank}(K)$, but all proper subgroups of $H$ which contain
$K$ have ranks $\geqslant \operatorname{rank}(K)$. Then is the inclusion of $H$ in $F$ the only
homomorphism $H \to F$ fixing all elements of $K$?

The rank of a finitely generated free group is its minimum number of generators, `Group.rank`.
-/
@[category research open, question, AMS 20]
theorem kourovka_20_8 {F : Type} [Group F] [IsFreeGroup F] (K H : Subgroup F)
    [Group.FG F] [Group.FG K] [Group.FG H] (hKH : K < H) (hHF : H < ⊤) (hrank : Group.rank H < Group.rank K)
    (hmin : ∀ L : Subgroup F, ∀ _ : Group.FG L, K ≤ L → L < H →
      Group.rank K ≤ Group.rank L) :
    ∀ φ : H →* F, (∀ k : K, φ (Subgroup.inclusion hKH.le k) = k) → φ = H.subtype := by
  sorry

/-- The inclusion of a subgroup fixes every element of a smaller subgroup. -/
@[category test, AMS 20]
theorem inclusion_fixes {F : Type} [Group F] {K H : Subgroup F} (hKH : K ≤ H) (k : K) :
    H.subtype (Subgroup.inclusion hKH k) = k := rfl

/-- The trivial subgroup is finitely generated of rank $0$. -/
@[category test, AMS 20]
theorem rank_bot (F : Type) [Group F] : Group.rank (⊥ : Subgroup F) = 0 :=
  Group.rank_eq_zero _

end Kourovka.«20.8»
