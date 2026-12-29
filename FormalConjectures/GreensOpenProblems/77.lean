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
public import FormalConjectures.ErdosProblems.«507»

/-!
# Ben Green's Open Problem 77

*References:*
- [Ben Green's Open Problem 77](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#problem.77)
- [OAI26] OpenAI, *A power improvement in the Heilbronn triangle lower bound*. OpenAI Math Release
  preprint (2026).
  https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/A-power-improvement-in-the-Heilbronn-triangle-lower-bound-September-25-2026/main.pdf
-/

@[expose] public section

open Erdos507 Filter Topology

namespace Green77

/--
Given $n$ points in the unit disc, must there be a triangle of area at most $n^{-2+o(1)}$
determined by them?

No. OpenAI [OAI26] gives a Lean proof that there are $\eta > 0$ and an unbounded sequence of
sizes $n$ for which some $n$ points in the unit square determine only triangles of area at least
$n^{-2+\eta}$. A translate of the unit square lies in the unit disc, so
$\alpha(n) \ge n^{-2+\eta}$ for these $n$. [OAI26, Theorem 1.1] states the bound for all large
$n$ (`Erdos507.erdos_507.variants.lower_power`).
-/
@[category research solved, question, AMS 5 52, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-07-000019&version=1"]
theorem green_77 :
    ¬ ∃ (o : ℕ → ℝ), Tendsto o atTop (𝓝 0) ∧
      α ≪ fun n ↦ n ^ (-2 + o n) := by
  sorry

end Green77
