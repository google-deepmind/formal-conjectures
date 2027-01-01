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
# Frog model wakeup time on the complete graph

Imported verbatim from [cmu-l3/reuF2F](https://github.com/cmu-l3/reuF2F) (MIT License, CMU L3 Lab, [arXiv:2610.27046](https://arxiv.org/abs/2610.27046)).

Authors: Nikki Cartern, Brittany Dygert, Matthew Junge, Stephen Lacina,
Collin Litterell, Austin Stromme, and Andrew You.
Origin: [University of Washington REU 2015](https://sites.math.washington.edu/~reu/papers/2015/).
Reference: N. Cartern, B. Dygert, M. Junge, S. Lacina, C. Litterell, A. Stromme, and A. You,
*Frog model wakeup time on the complete graph*, arXiv:1510.05995.
-/

@[expose] public section

open Filter MeasureTheory
open scoped Topology ENNReal

namespace REUF2F.Cartern2015Frog
/-- The awake sets and frog positions over time, from the initial state (Section 2.1). Only awake
frogs move in a step, and frogs at their destinations wake afterwards. -/
noncomputable def frogStates {n : ℕ} (root : Fin n)
    (moves : List (Fin n → Fin n)) : List (Finset (Fin n) × (Fin n → Fin n)) :=
  moves.scanl (fun s move ↦
    let position := fun v ↦ if v ∈ s.1 then move v else s.2 v
    (s.1 ∪ s.1.image position, position)) ({root}, id)

open scoped Classical in
/-- **Further Question (ii)** (Section 1.2). For each fixed positive edge density, the frog model
on an Erdos-Renyi graph wakes every frog in logarithmic time with high probability. -/
@[category research open, AMS 5 60]
theorem further_questions_ii (p : unitInterval) (hp : 0 < (p : ℝ)) :
    ∃ C > (0 : ℝ),
      Tendsto (fun n : ℕ ↦
        ∫⁻ G : SimpleGraph (Fin (n + 1)),
          ∑' moves : Fin ⌊C * Real.log (n + 1)⌋₊ → Fin (n + 1) → Fin (n + 1),
            if ((frogStates 0 (List.ofFn moves)).getLastD ({0}, id)).1 = Finset.univ then
              ∏ t : Fin ⌊C * Real.log (n + 1)⌋₊, ∏ v : Fin (n + 1),
                let s := (frogStates 0 (List.ofFn moves)).getD t.val ({0}, id)
                let jump := if v ∈ s.1 then
                  if h : (G.neighborFinset (s.2 v)).Nonempty then
                    PMF.uniformOfFinset (G.neighborFinset (s.2 v)) h
                  else PMF.pure (s.2 v)
                else PMF.pure (s.2 v)
                jump (moves t v)
            else 0
          ∂(SimpleGraph.binomialRandom (Fin (n + 1)) p))
        atTop (𝓝 1) := by
  sorry

end REUF2F.Cartern2015Frog
