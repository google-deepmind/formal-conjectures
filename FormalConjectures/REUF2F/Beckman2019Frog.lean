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
# The frog model on trees with drift

Imported verbatim from [cmu-l3/reuF2F](https://github.com/cmu-l3/reuF2F) (MIT License, CMU L3 Lab, [arXiv:2610.27046](https://arxiv.org/abs/2610.27046)).

Authors: Erin Beckman, Natalie Frank, Yufeng Jiang, Matthew Junge, and Si Tang.
Origin: [Duke DOmath 2018](https://math.duke.edu/domath/2018).
Reference: E. Beckman, N. Frank, Y. Jiang, M. Junge, and S. Tang, *The frog model on trees with
drift*, Electron. Commun. Probab. **24** (2019); doi:10.1214/19-ECP235; arXiv:1808.03283v1.
-/

@[expose] public section

noncomputable section

namespace REUF2F.Beckman2019Frog
open MeasureTheory ProbabilityTheory
open scoped Topology

/-- Vertices of the rooted `d`-ary tree as words with zero-based child labels (Section 5). -/
abbrev Vertex (d : ℕ) := List (Fin d)

/-- The one-per-site frog model: active frog labels and positions after each simultaneous step
(Section 1). Instructions are indexed by time and frog label, with `true` selecting the parent
except at the root; woken frogs start moving at the next step. -/
def frogProcess {d : ℕ} (instructions : ℕ × Vertex d → Bool × Fin d) :
    ℕ → Finset (Vertex d) × (Vertex d → Vertex d)
  | 0 => ({[]}, id)
  | t + 1 =>
      let state := frogProcess instructions t
      let position := fun v ↦
        if v ∈ state.1 then
          let x := state.2 v
          if x ≠ [] ∧ (instructions (t, v)).1 = true then x.dropLast
          else x ++ [(instructions (t, v)).2]
        else state.2 v
      (state.1 ∪ state.1.image position, position)

/-- The critical drift: the infimum of recurrent drifts for the one-per-site frog model
(Section 1, p. 2). The recurrence set need not be an interval or contain its infimum. -/
def criticalDrift (d : ℕ) [NeZero d] : ℝ :=
  sInf {r : ℝ | ∃ p : unitInterval, r = (p : ℝ) ∧
    ∀ᵐ instructions ∂Measure.infinitePi (fun _ : ℕ × Vertex d ↦
      (bernoulliMeasure true false p).prod (PMF.uniformOfFintype (Fin d)).toMeasure),
      Set.Infinite {t : ℕ | ∃ v ∈ (frogProcess instructions t).1,
        (frogProcess instructions t).2 v = []}}

/-- **Open problem** (Section 1, p. 2). The critical drift weakly decreases as the
degree increases, and hence has a real limit.

No specific limit or strict decrease is asserted. The root always moves to a child, even at
drift one. -/
@[category research open, AMS 60]
theorem critical_drift_monotonicity :
    (∀ d : ℕ, ∀ hd : 2 ≤ d,
      letI : NeZero d := ⟨by omega⟩
      criticalDrift (d + 1) ≤ criticalDrift d) ∧
    ∃ L : ℝ, Filter.Tendsto (fun n : ℕ ↦ criticalDrift (n + 2))
      Filter.atTop (𝓝 L) := by
  sorry

end REUF2F.Beckman2019Frog
