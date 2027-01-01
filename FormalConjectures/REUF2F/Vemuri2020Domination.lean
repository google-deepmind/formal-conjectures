/-
Copyright 2027 The Formal Conjectures Authors.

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
# Domination in Direct Products of Complete Graphs

Imported verbatim from [cmu-l3/reuF2F](https://github.com/cmu-l3/reuF2F) (MIT License, CMU L3 Lab, [arXiv:2610.27046](https://arxiv.org/abs/2610.27046)).

Author: Harish Vemuri.
Origin: [University of Minnesota Duluth REU 2019](https://www.d.umn.edu/~jgallian/progbib.html).
Reference: H. Vemuri, *Domination in direct products of complete graphs*, Discrete Appl. Math.
**285** (2020), 473-482; arXiv:1908.02445v1.
-/

@[expose] public section

namespace REUF2F.Vemuri2020Domination
open Finset

/-- The total domination number: the least size of a finite set whose open neighborhoods cover
the graph (Section 1). The target graphs are finite without isolates. -/
noncomputable def totalDominationNumber {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ D : Finset V, #D = k ∧
    ∀ v : V, ∃ w ∈ D, G.Adj v w}

/-- The Jacobsthal function `g(n)`: the least positive interval length forcing an integer
coprime to `n` in every interval of positive integers (Section 1). -/
noncomputable def jacobsthal (n : ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ ∀ a > 0,
    ∃ i : ℕ, i < m ∧ Nat.Coprime (a + i) n}

/-- **Conjecture 1.11** (p. 4). Every positive gap from Jacobsthal's function to total
domination occurs for integers with arbitrarily many distinct prime factors. -/
@[category research open, AMS 5 11]
theorem conjecture_1_11 (j : ℕ) (hj : 0 < j) (K : ℕ) :
    ∃ n ≥ 2, K ≤ #n.primeFactors ∧
      totalDominationNumber (SimpleGraph.addCayley {x : ZMod n | IsUnit x}) + j ≤
        jacobsthal n := by
  sorry

end REUF2F.Vemuri2020Domination
