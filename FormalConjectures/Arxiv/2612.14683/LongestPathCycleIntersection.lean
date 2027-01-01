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
# Intersection of a longest path and a longest cycle

*References:*
- [arXiv:2612.14683](https://arxiv.org/abs/2612.14683)
  **Intersection of a longest path and a longest cycle**
  by *Xingzhi Zhan*, Conjecture 1.

A longest path is called a *detour* and a longest cycle a *cummerbund*. Smith's conjecture says
that any two cummerbunds in a $k$-connected graph, $k \geq 2$, share at least $k$ vertices, and
Hippchen proposed the same bound for two detours. Zhan conjectures the mixed statement: a detour
and a cummerbund in a $k$-connected graph always have at least $k$ common vertices. The paper
proves this for $2 \leq k \leq 7$ and shows that the bound $k$ is sharp for every $k \geq 2$.
-/

@[expose] public section

open SimpleGraph

namespace Arxiv.«2612.14683»

/-- A walk `p` is a **longest path** (a detour) of `G` if it is a path and no path of `G` is
longer. -/
def IsLongestPath {V : Type*} (G : SimpleGraph V) {u v : V} (p : G.Walk u v) : Prop :=
  p.IsPath ∧ ∀ (u' v' : V) (q : G.Walk u' v'), q.IsPath → q.length ≤ p.length

/-- A closed walk `c` is a **longest cycle** (a cummerbund) of `G` if it is a cycle and no cycle
of `G` is longer. -/
def IsLongestCycle {V : Type*} (G : SimpleGraph V) {u : V} (c : G.Walk u u) : Prop :=
  c.IsCycle ∧ ∀ (v : V) (q : G.Walk v v), q.IsCycle → q.length ≤ c.length

/--
**Conjecture 1 (Zhan, 2026).** Let $k \geq 2$ be an integer. A longest path and a longest cycle
in a $k$-connected graph always have at least $k$ common vertices.
-/
@[category research open, AMS 5]
theorem longest_path_longest_cycle_intersection :
    ∀ (k : ℕ), 2 ≤ k →
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V), IsKConnected G k →
      ∀ (u v : V) (P : G.Walk u v), IsLongestPath G P →
      ∀ (w : V) (C : G.Walk w w), IsLongestCycle G C →
        k ≤ (P.support.toFinset ∩ C.support.toFinset).card := by
  sorry

end Arxiv.«2612.14683»
