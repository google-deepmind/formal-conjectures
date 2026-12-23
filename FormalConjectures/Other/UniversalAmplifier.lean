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
# Existence of a universal amplifier of selection

Ismaël Jecker asks whether, for a given mutant fitness $r > 1$, there is a population graph
on which a mutation at every vertex has higher fixation probability than a mutation in a
well-mixed population of the same size.

* [Jecker, *Existence of a universal amplifier of selection*, Automata Exchange, problem 19.17
  (2019)](https://automata.exchange/19.17-existence-of-a-universal-amplifier-of-selection/)
* [OpenTCS problem entry](https://www.opentcs.cc/problems/existence-of-a-universal-amplifier-of-selection/)
-/

@[expose] public section

namespace UniversalAmplifier

open scoped ENNReal NNReal

/-- Does there exist, for each relative fitness $r > 1$, a connected graph on $n$ vertices
such that the birth-death fixation probability from every singleton mutant exceeds
$(1-r^{-1})/(1-r^{-n})$, the fixation probability on the complete graph?
The restriction $n \geq 2$ excludes the singleton population, already at fixation. -/
@[category research open, question, AMS 5 60 92]
theorem exists_universalAmplifier (r : ℝ≥0) (hr : 1 < r) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)), 2 ≤ n ∧ G.Connected ∧
      ∀ v, MoranProcess.fixationProbability G G r {v} >
        ENNReal.ofReal ((1 - (r : ℝ)⁻¹) / (1 - ((r : ℝ)⁻¹) ^ n)) := by
  sorry

end UniversalAmplifier
