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
# Mutual invasion of regular graphs

Consider a birth-death Moran process in which mutants and residents have the same reproductive
fitness but use different connected reproduction graphs on the same vertex set. Write
$\rho(G,H)$ for the probability that a single mutant using $G$, placed uniformly at random,
fixates in a population of residents using $H$.

*References:*
- [Tkadlec, Kaveh, Chatterjee and Nowak, *Natural selection of mutants that modify population
  structure*](https://arxiv.org/abs/2111.10890), Section 3, final paragraph.
- [Tkadlec, Kaveh, Chatterjee and Nowak, *Evolutionary dynamics of mutants that modify population
  structure*](https://doi.org/10.1098/rsif.2023.0355), Section 4.
-/

@[expose] public section

namespace MutualInvasion

open scoped ENNReal

open scoped Classical in
/-- Do there exist two connected regular graphs $G,H$ on the same $n$ vertices such that both
$\rho(G,H)>1/n$ and $\rho(H,G)>1/n$? The graphs may have different regular degrees. -/
@[category research open, question, AMS 5 60 92]
theorem exists_mutualInvasion :
    ∃ (n d e : ℕ) (G H : SimpleGraph (Fin n)), 2 ≤ n ∧
      G.Connected ∧ H.Connected ∧ G.IsRegularOfDegree d ∧ H.IsRegularOfDegree e ∧
      1 / (n : ℝ≥0∞) < MoranProcess.uniformFixationProbability H G 1 ∧
      1 / (n : ℝ≥0∞) < MoranProcess.uniformFixationProbability G H 1 := by
  sorry

end MutualInvasion
