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

public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.Order.Lattice.Nat

/-!
# Nilpotent series and nilpotent length

A group $G$ has a subnormal series of length $n$ with nilpotent factors when there are subgroups
$1 = S_0 \trianglelefteq S_1 \trianglelefteq \cdots \trianglelefteq S_n = G$ such that each
factor $S_{i+1} / S_i$ is nilpotent. The nilpotent length of $G$ is the least such $n$.

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problems 17.30 and 18.102.
-/

@[expose] public section

namespace Group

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

/-- The nilpotent length of $G$: the least length of a subnormal series with nilpotent factors. -/
noncomputable def nilpotentLength (G : Type*) [Group G] : ℕ :=
  sInf {n : ℕ | HasNilpotentSeries G n}

end Group
