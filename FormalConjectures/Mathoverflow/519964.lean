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
# Mathoverflow 519964

Is it known that there exists a $g_0$ such that any graph with minimum degree at least $3$ and
girth at least $g_0$ must contain a cycle whose length is a power of $2$? The question asks about
versions with and without a maximum degree restriction; the unrestricted version is formalized
here. Without the girth hypothesis this is Erdős's conjecture that every graph of minimum degree
at least $3$ has a cycle of length a power of $2$ (see Erdős Problem 64).

*References:*
- [mathoverflow/519964](https://mathoverflow.net/questions/519964)
-/

@[expose] public section

open SimpleGraph

namespace Mathoverflow519964

/--
Does there exist $g_0$ such that every finite graph with minimum degree at least $3$ and girth at
least $g_0$ contains a cycle whose length is a power of $2$?
-/
@[category research open, question, AMS 5]
theorem mathoverflow_519964 :
    ∃ g₀ : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      3 ≤ G.minDegree → g₀ ≤ G.girth →
        ∃ (v : V) (c : G.Walk v v) (k : ℕ), c.IsCycle ∧ c.length = 2 ^ k := by
  sorry

end Mathoverflow519964
