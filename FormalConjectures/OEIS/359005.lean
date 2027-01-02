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
# OEIS A359005: Jane Street's infinite sidewalk's greedy walk

The Jane Street greedy walk is obtained by starting on slab 0 of Jane Street's infinite sidewalk
(OEIS A358838) and always jumping backwards preferably than forwards. It is forbidden to visit
a slab more than once. The sequence is well-defined and never repeats. It is conjectured that
the sequence is a bijection from the nonnegative integers to themselves.

*References:*
- [OEIS A359005](https://oeis.org/A359005)
-/

@[expose] public section

namespace OeisA359005

/-- The length function for the jump size, $L(n) = 1 + n/2$. -/
def L (n : ℕ) : ℕ := 1 + n / 2

/-- Predicate for a sequence being the Jane Street greedy walk. -/
def IsGreedyWalk (w : ℕ → ℕ) : Prop :=
  w 0 = 0 ∧ Function.Injective w ∧ ∀ t : ℕ,
    let cur := w t
    let back := cur - L cur
    let fwd := cur + L cur
    let visited := {v : ℕ | ∃ i ≤ t, w i = v}
    if cur ≥ L cur ∧ back ∉ visited then
      w (t + 1) = back
    else
      w (t + 1) = fwd

/--
The Jane Street greedy walk sequence visits all nonnegative integers.
That is, the sequence $w$ is a surjective mapping of the nonnegative numbers onto themselves.
-/
@[category research open, AMS 5 11]
theorem greedy_walk_surjective :
    ∀ w : ℕ → ℕ, IsGreedyWalk w → Function.Surjective w := by
  sorry

end OeisA359005
