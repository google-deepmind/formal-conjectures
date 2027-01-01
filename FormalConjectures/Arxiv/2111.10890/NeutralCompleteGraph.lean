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
# Neutral fixation on complete and noncomplete graphs

In a birth-death Moran process, mutants and residents have equal reproductive fitness and
may disperse offspring on different connected graphs on the same vertex set. Write
$\rho(G,H)$ for the eventual fixation probability of a single uniformly placed mutant using
$G$ when residents use $H$. For the complete graph $K_n$, the neutral baseline is $1/n$.

*References:*
- [Tkadlec, Kaveh, Chatterjee and Nowak, *Natural selection of mutants that modify population
  structure*](https://arxiv.org/abs/2111.10890), Section 3, first question in the discussion.
- [Published version, *Evolutionary dynamics of mutants that modify population
  structure*](https://doi.org/10.1098/rsif.2023.0355), Section 4.
-/

@[expose] public section

namespace NeutralCompleteGraph

open scoped ENNReal

/-- If a neutral mutant disperses on a connected noncomplete graph $G$ while the residents
use the complete graph $K_n$, is $\rho(G,K_n)<1/n$? -/
@[category research open, question, AMS 5 60 92]
theorem fixationProbability_lt_complete (n : ℕ) (hn : 2 ≤ n)
    (G : SimpleGraph (Fin n)) (hG : G.Connected) (hne : G ≠ ⊤) :
    MoranProcess.uniformFixationProbability ⊤ G 1 < 1 / (n : ℝ≥0∞) := by
  sorry

/-- If a neutral mutant disperses on the complete graph $K_n$ while the residents
use a connected noncomplete graph $G$, is $\rho(K_n,G)>1/n$? -/
@[category research open, question, AMS 5 60 92]
theorem complete_lt_fixationProbability (n : ℕ) (hn : 2 ≤ n)
    (G : SimpleGraph (Fin n)) (hG : G.Connected) (hne : G ≠ ⊤) :
    1 / (n : ℝ≥0∞) < MoranProcess.uniformFixationProbability G ⊤ 1 := by
  sorry

end NeutralCompleteGraph
