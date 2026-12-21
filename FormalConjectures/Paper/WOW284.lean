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
# Written on the Wall, conjecture 284

This is conjecture 284 in Fajtlowicz's list of Graffiti conjectures [WOW, p. 79].
We follow [AH14, Conjecture 7.16] in making the order and connectivity assumptions explicit.

*References:*
* [WOW] S. Fajtlowicz, *Written on the Wall*, pp. 77, 79.
[284](https://independencenumber.wordpress.com/wp-content/uploads/2012/08/wow-july2004.pdf#page=79)
* [AH14] M. Aouchiche and P. Hansen, *Distance spectra of graphs: A survey*,
  [Linear Algebra Appl. 458 (2014), 301–386](https://doi.org/10.1016/j.laa.2014.06.010).
* [Pet26] S. Petkov, *Counterexamples, Spectral Obstructions, and Deletion Stability
  for WOW-284*, [arXiv:2607.27452](https://arxiv.org/abs/2607.27452).
-/

@[expose] public section

namespace WOW284

variable {V : Type*}

open scoped Classical in
/-- The dual degree of `v` is the mean of the degrees of its neighbors [WOW, p. 77].
For an isolated vertex this expression gives zero. -/
noncomputable def dualDegree [Fintype V] (G : SimpleGraph V) (v : V) : ℝ :=
  (∑ u ∈ G.neighborFinset v, (G.degree u : ℝ)) / G.degree v

/-- Symmetry of graph distance makes the real distance matrix Hermitian. -/
@[category API, AMS 5]
lemma distanceMatrix_isHermitian (G : SimpleGraph V) :
    (Matrix.of fun u v ↦ (G.dist u v : ℝ)).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro u v
  simp [SimpleGraph.dist_comm]

/-- **WOW-284** asserted that in any connected graph on at least three vertices of
girth at least five, the minimum dual degree is at most the negative of the least
eigenvalue of the distance matrix `D` [AH14, Conjecture 7.16]. We express the latter
quantity as the largest eigenvalue of `-D`.

The Hoffman–Singleton graph has 50 vertices, girth five and degree seven at every
vertex. Its least distance eigenvalue is `-4`, so the proposed bound would read
`7 ≤ 4` [Pet26]. -/
@[category research solved, AMS 5]
theorem wow_284 :
    ¬ ∀ (V : Type*) [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V),
        3 ≤ Fintype.card V → G.Connected → 5 ≤ G.egirth →
          (⨅ v, dualDegree G v) ≤ (distanceMatrix_isHermitian G).neg.maxEigenvalue := by
  sorry

end WOW284
