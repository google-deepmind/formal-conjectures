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
# The largest tanglegram crossing number

The crossing number of a tanglegram is the least number of crossing matching-edge pairs over
all layouts of its two trees. Let $\gamma(n)$ be the maximum crossing number among all
tanglegrams with $n$ matched leaf pairs. Anderson et al. obtained the leading asymptotic
order of $\gamma(n)$ and asked about its exact maximum in §6. Czabarka, Liu and Székely
subsequently improved its upper and lower bounds.

*References:*
- [Anderson et al., *Analogies between the crossing number and the tangle crossing
  number*](https://arxiv.org/abs/1709.08119), §6.
- [Czabarka, Liu and Székely, *The largest crossing number of tanglegrams*](https://arxiv.org/abs/2307.04309).
-/

@[expose] public section

namespace MaximumTangleCrossingNumber

/-- The largest crossing number of a tanglegram with $n$ matched leaf pairs. -/
def maximum_crossing_number.answer (n : ℕ) : ℕ := by sorry

/-- Determine $\gamma(n)$, the maximum tangle crossing number over all size-$n$ tanglegrams.
Every tanglegram has some layout with at most $\gamma(n)$ crossings, and some tanglegram
requires at least $\gamma(n)$ crossings in every layout. -/
@[category research open, question value, AMS 5 92]
theorem maximum_crossing_number (n : ℕ) (hn : 1 ≤ n) :
    (∀ T : Tanglegram (Fin n), ∃ L : T.Layout,
      L.crossingCount ≤ maximum_crossing_number.answer n) ∧
    ∃ T : Tanglegram (Fin n), ∀ L : T.Layout,
      maximum_crossing_number.answer n ≤ L.crossingCount := by
  sorry

end MaximumTangleCrossingNumber
