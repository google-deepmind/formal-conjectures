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
# Problem 11.72

by A. Yu. Olshanskii

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 11.72.
-/

@[expose] public section

namespace Kourovka.«11.72»

/-- The free group of the variety defined by $W$, on the generating set $X$. -/
abbrev RelativelyFree (W : Set (FreeGroup ℕ)) (X : Type) : Type :=
  FreeGroup X ⧸ Group.verbalSubgroup W (FreeGroup X)

/--
Let $V$ be a non-regular variety of groups, that is, the free group $F_{n+1}(V)$ embeds into
$F_n(V)$ for some $n$. Is every countable group in $V$ embeddable into an $n$-generated group
in $V$?

Every variety of groups is defined by a set $W$ of identities in countably many variables.
-/
@[category research open, question, AMS 20]
theorem kourovka_11_72 :
    ∀ (W : Set (FreeGroup ℕ)) (n : ℕ),
      (∃ e : RelativelyFree W (Fin (n + 1)) →* RelativelyFree W (Fin n),
        Function.Injective e) →
      ∀ (G : Type) [Group G], Countable G → Group.SatisfiesLaws W G →
        ∃ (H : Type) (_ : Group H), Group.SatisfiesLaws W H ∧
          (∃ S : Finset H, S.card ≤ n ∧ Subgroup.closure (S : Set H) = ⊤) ∧
          ∃ e : G →* H, Function.Injective e := by
  sorry

/-- Every group belongs to the variety defined by no identities. -/
@[category test, AMS 20]
theorem satisfies_empty (G : Type*) [Group G] : Group.SatisfiesLaws ∅ G := by
  intro w hw
  exact False.elim hw

end Kourovka.«11.72»
