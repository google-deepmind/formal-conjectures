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

public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Cages

A $(k,g)$-cage is a $k$-regular graph of girth $g$ with the fewest vertices.
-/

@[expose] public section

namespace SimpleGraph

/-- A $(k,g)$-graph is a finite $k$-regular graph of girth $g$. The hypothesis
$3 \le g$ excludes the junk value $0$ of Mathlib's girth on acyclic graphs. -/
def IsKGGraph {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (k g : ℕ) : Prop :=
  3 ≤ g ∧ G.IsRegularOfDegree k ∧ G.girth = g

/-- A $(k,g)$-cage is a $(k,g)$-graph whose order is at most the order of every
$(k,g)$-graph. -/
def IsCage {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (k g : ℕ) : Prop :=
  IsKGGraph G k g ∧
    ∀ {W : Type} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
      IsKGGraph H k g → Fintype.card V ≤ Fintype.card W

end SimpleGraph
