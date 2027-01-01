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
# Erdős Problem 1068

*Reference:* [erdosproblems.com/1068](https://www.erdosproblems.com/1068)
-/

@[expose] public section

open Cardinal SimpleGraph

namespace Erdos1068

set_option linter.style.formal_proof_palomar false in
/--
Does every graph with chromatic number $\aleph_1$ contain a countable subgraph which is
infinitely connected?
-/
@[category research solved, question, AMS 5,
  formal_proof using lean4 at "https://github.com/miraleung/formal-conjectures-proofs/tree/e9d5fe02a609187db84fd7e2d27c0199b09d4fd0/erdos-1068"]
theorem erdos_1068 :
    ¬ ∀ (V : Type) (G : SimpleGraph V), G.chromaticCardinal = ℵ_ 1 →
      ∃ s : Set V, s.Countable ∧ InfinitelyConnected (G.induce s) := by
  sorry

end Erdos1068
