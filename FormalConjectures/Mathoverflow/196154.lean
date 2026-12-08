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
# Torsion in profinite groups

*Reference:* [mathoverflow/196154](https://mathoverflow.net/questions/196154)
asked by user [*Pablo*](https://mathoverflow.net/users/38889/pablo)

A profinite group is a compact, Hausdorff, totally disconnected topological group. It is finitely
generated (topologically) if some finite subset generates a dense subgroup.
-/

@[expose] public section

namespace Mathoverflow196154

/--
Is there a finitely generated profinite group $G$ with a closed subgroup $K$ of infinite index
such that for every $g \in G$ there is some $n \geq 1$ with $g^n \in K$?
-/
@[category research open, question, AMS 20 22]
theorem exists_profinite_power_mem_closed_infinite_index :
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G)
      (_ : CompactSpace G) (_ : T2Space G) (_ : TotallyDisconnectedSpace G),
      (∃ S : Finset G, (Subgroup.closure (S : Set G)).topologicalClosure = ⊤) ∧
      ∃ K : Subgroup G, IsClosed (K : Set G) ∧ ¬ K.FiniteIndex ∧
        ∀ g : G, ∃ n : ℕ, 0 < n ∧ g ^ n ∈ K := by
  sorry

/--
Can such a $G$ be a pro-$p$ group for some prime $p$, i.e. every open normal subgroup has index a
power of $p$?
-/
@[category research open, question, AMS 20 22]
theorem exists_pro_p_power_mem_closed_infinite_index :
    ∃ (p : ℕ) (_ : p.Prime) (G : Type) (_ : Group G) (_ : TopologicalSpace G)
      (_ : IsTopologicalGroup G) (_ : CompactSpace G) (_ : T2Space G)
      (_ : TotallyDisconnectedSpace G),
      (∀ U : Subgroup G, IsOpen (U : Set G) → U.Normal → ∃ k : ℕ, U.index = p ^ k) ∧
      (∃ S : Finset G, (Subgroup.closure (S : Set G)).topologicalClosure = ⊤) ∧
      ∃ K : Subgroup G, IsClosed (K : Set G) ∧ ¬ K.FiniteIndex ∧
        ∀ g : G, ∃ n : ℕ, 0 < n ∧ g ^ n ∈ K := by
  sorry

end Mathoverflow196154
