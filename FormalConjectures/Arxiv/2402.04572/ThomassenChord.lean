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
# Thomassen's chord conjecture and Zhan's bound vertex conjecture

Thomassen conjectured in 1976 that every longest cycle in a 3-connected graph has a chord. Harvey
asked the same for 2-connected graphs of minimum degree at least 3, which implies Thomassen's
conjecture. Zhan proposes a stronger statement about longest paths: in a `k`-connected graph with
`k ≥ 2`, a longest path between two vertices has `k - 1` internal vertices all of whose neighbors
lie on the path. For `k = 2` and adjacent endpoints on a longest cycle, this gives Harvey's
conjecture.

Thomassen proved his conjecture for cubic graphs, and Zhan's conjecture was checked by computer
for all graphs of order at most `10`.

*Reference:* [A conjecture implying Thomassen's chord conjecture in graph theory](https://arxiv.org/abs/2402.04572)

**A conjecture implying Thomassen's chord conjecture in graph theory**
by *Xingzhi Zhan*
-/

@[expose] public section

open SimpleGraph

namespace Arxiv.«2402.04572»

/-- **Thomassen's chord conjecture** (1976): every longest cycle in a 3-connected graph has a
chord. -/
@[category research open, AMS 5]
theorem thomassen_chord_conjecture {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : IsKConnected G 3)
    {a : V} (C : G.Walk a a) (hC : C.IsCycle) (hlen : C.length = G.circumference) :
    ∃ e, C.IsChord e := by
  sorry

/-- **Harvey's conjecture** (2017): every longest cycle in a 2-connected graph with minimum
degree at least `3` has a chord. It implies Thomassen's chord conjecture. -/
@[category research open, AMS 5]
theorem harvey_conjecture {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : IsKConnected G 2) (hδ : 3 ≤ G.minDegree)
    {a : V} (C : G.Walk a a) (hC : C.IsCycle) (hlen : C.length = G.circumference) :
    ∃ e, C.IsChord e := by
  sorry

/-- **Zhan's conjecture**: let `G` be `k`-connected with `k ≥ 2` and let `x ≠ y` be vertices. Every
longest `(x, y)`-path `P` contains at least `k - 1` internal vertices `v` all of whose neighbors lie
on `P`. It implies Harvey's conjecture, and hence Thomassen's. -/
@[category research open, AMS 5]
theorem zhan_conjecture {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) (hk : 2 ≤ k) (hG : IsKConnected G k)
    {x y : V} (hxy : x ≠ y) (P : G.Walk x y) (hP : P.IsPath)
    (hmax : ∀ Q : G.Walk x y, Q.IsPath → Q.length ≤ P.length) :
    k - 1 ≤ {v | v ∈ P.support ∧ v ≠ x ∧ v ≠ y ∧ ∀ w, G.Adj v w → w ∈ P.support}.ncard := by
  sorry

end Arxiv.«2402.04572»
