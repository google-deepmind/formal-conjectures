/-
Copyright 2025 The Formal Conjectures Authors.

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
# Erdős Problem 108

*Reference:* [erdosproblems.com/108](https://www.erdosproblems.com/108)
-/

@[expose] public section

universe u

namespace Erdos108

open Erdos108

set_option linter.style.formal_proof_palomar false in
/--
For every r ≥ 4 and k ≥ 2 is there some finite f(k,r) such that every graph of chromatic number ≥ f(k,r)
contains a subgraph of girth ≥ r and chromatic number ≥ k?

The answer is no for $r \geq 5$. See the reference above.

A Lean 4 formalisation is available at
[JENW1N/complete-math-solutions](https://github.com/JENW1N/complete-math-solutions/blob/caa0b07847cc94a071215de82036be4b5805ee0c/accepted/erdos108.lean#L1845).
-/
@[category research solved, question, AMS 5, formal_proof using lean4 at
  "https://github.com/JENW1N/complete-math-solutions/blob/caa0b07847cc94a071215de82036be4b5805ee0c/accepted/erdos108.lean#L1845"]
theorem erdos_108 :
    ¬ ∀ r ≥ 4, ∀ k ≥ (2 : ℕ), ∃ (f : ℕ),
    ∀ (V : Type u) (G : SimpleGraph V) (_ : Nonempty V)
      (hchro : f ≤ SimpleGraph.chromaticNumber G),
    ∃ (H : G.Subgraph), (SimpleGraph.girth H.coe ≥ r) ∧
    (SimpleGraph.chromaticNumber H.coe ≥ k) := by
  sorry

-- TODO: Proof for the case r=4 and statement for the infinite case

end Erdos108
