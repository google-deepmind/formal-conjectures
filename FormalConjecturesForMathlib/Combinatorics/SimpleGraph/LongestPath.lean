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

public import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# Longest paths

A walk is a longest path when it is a path and no path of the graph is longer.
-/

@[expose] public section

namespace SimpleGraph

/-- A walk `p` in a simple graph `G` is a **longest path** if it is a path (no repeated
vertices) and its length is at least the length of every path in `G`. -/
def IsLongestPath {V : Type*} (G : SimpleGraph V) {u v : V} (p : G.Walk u v) : Prop :=
  p.IsPath ∧ ∀ (u' v' : V) (q : G.Walk u' v'), q.IsPath → q.length ≤ p.length

end SimpleGraph
