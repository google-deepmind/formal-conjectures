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
# The Magnant–Martin path-cover conjecture

In 2009, Colton Magnant and Daniel M. Martin [MM09] conjectured that the vertex set of every
$d$-regular simple graph $G$ on $n$ vertices can be partitioned into at most $n / (d + 1)$
vertex-disjoint paths.

The bound is best possible, as shown by a disjoint union of copies of $K_{d+1}$, each of which
requires at least one path. Magnant and Martin [MM09] proved the conjecture for $d \le 5$,
Feige and Fuchs [FF22] proved it for $d = 6$, and Gruslys and Letzter [GL21] proved it when
$d = \Omega(n)$ (in fact partitioning $V(G)$ into cycles). The general conjecture remains open.

*References:*
- [MM09] C. Magnant and D. M. Martin, *A note on the path cover number of regular graphs*,
  Australas. J. Combin. **43** (2009), 211–217.
- [FF22] U. Feige and E. Fuchs, *On the path partition number of 6-regular graphs*,
  J. Graph Theory **101** (2022), 445–478.
  [doi:10.1002/jgt.22830](https://doi.org/10.1002/jgt.22830)
- [GL21] V. Gruslys and S. Letzter, *Cycle partitions of regular graphs*, Combin. Probab. Comput.
  **30** (2021), 526–549. [arXiv:1808.00851](https://arxiv.org/abs/1808.00851)
-/

@[expose] public section

namespace MagnantMartinConjecture

open SimpleGraph

/--
**Magnant–Martin conjecture** (Magnant–Martin, 2009):
The vertex set of every $d$-regular finite simple graph $G$ on $n$ vertices can be partitioned into
at most $n / (d + 1)$ vertex-disjoint paths, i.e., `G.pathCoverNumber * (d + 1) ≤ Fintype.card V`.
-/
@[category research open, AMS 5]
theorem magnant_martin_conjecture {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (hreg : G.IsRegularOfDegree d) :
    G.pathCoverNumber * (d + 1) ≤ Fintype.card V := by
  sorry

/-- Sanity check ($d = 0$): every $0$-regular graph on $n$ vertices can be covered by $n$
single-vertex paths, so `G.pathCoverNumber * (0 + 1) ≤ Fintype.card V`. -/
@[category test, AMS 5]
theorem magnant_martin_zero_regular {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (_hreg : G.IsRegularOfDegree 0) :
    G.pathCoverNumber * (0 + 1) ≤ Fintype.card V := by
  rw [zero_add, mul_one]
  let P : Finset (Finset V) := Finset.univ.image (fun v : V => ({v} : Finset V))
  have hcard : P.card = Fintype.card V := by
    rw [Finset.card_image_of_injective _ (fun _ _ h => Finset.singleton_injective h),
      Finset.card_univ]
  have hcov : G.IsPathCover P := by
    refine ⟨?_, ?_, ?_⟩
    · intro s1 hs1 s2 hs2 hne
      rcases Finset.mem_image.mp hs1 with ⟨u, -, rfl⟩
      rcases Finset.mem_image.mp hs2 with ⟨v, -, rfl⟩
      simp only [Finset.disjoint_singleton]
      exact fun huv => hne (by rw [huv])
    · intro v _
      exact Finset.mem_biUnion.mpr ⟨{v}, Finset.mem_image_of_mem _ (Finset.mem_univ v), by simp⟩
    · intro s hs
      rcases Finset.mem_image.mp hs with ⟨v, -, rfl⟩
      exact ⟨v, v, Walk.nil, Walk.IsPath.nil, by simp⟩
  exact Nat.sInf_le ⟨P, hcard, hcov⟩

end MagnantMartinConjecture
