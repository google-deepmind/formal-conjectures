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
# Problem 17.30

by V. V. Bludov, J. R. J. Groves

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 17.30.
-/

@[expose] public section

namespace Kourovka.«17.30»

/--
The group $G$ has a subnormal series of length $n$ with nilpotent factors:
$1 = S_0 \trianglelefteq S_1 \trianglelefteq \cdots \trianglelefteq S_n = G$.
-/
def HasNilpotentSeries (G : Type*) [Group G] (n : ℕ) : Prop :=
  ∃ S : Fin (n + 1) → Subgroup G,
    S 0 = ⊥ ∧ S (Fin.last n) = ⊤ ∧
      ∀ i : Fin n, S i.castSucc ≤ S i.succ ∧
        ∃ _ : ((S i.castSucc).subgroupOf (S i.succ)).Normal,
          Group.IsNilpotent ((S i.succ) ⧸ (S i.castSucc).subgroupOf (S i.succ))

/--
Is there a constant $\ell$ such that every finitely presented soluble group has a subgroup of
finite index whose nilpotent length is at most $\ell$?

Every soluble group has finite nilpotent length, since the factors of its derived series are
abelian.
-/
@[category research open, question, AMS 20]
theorem kourovka_17_30 :
    ∃ l : ℕ, ∀ (G : Type) (_ : Group G), Group.IsFinitelyPresented G → Group.IsSolvable G →
      ∃ H : Subgroup G, H.FiniteIndex ∧ ∃ k ≤ l, HasNilpotentSeries H k := by
  sorry

/-- The trivial subgroup of any group has a nilpotent series of length zero. -/
@[category test, AMS 20]
theorem hasNilpotentSeries_bot (G : Type*) [Group G] :
    HasNilpotentSeries (⊥ : Subgroup G) 0 := by
  refine ⟨fun _ => ⊥, rfl, ?_, ?_⟩
  · exact (Subsingleton.elim _ _)
  · intro i
    exact Fin.elim0 i

end Kourovka.«17.30»
