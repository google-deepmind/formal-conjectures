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
# OEIS A289674

Consider a Post tag system over the alphabet {1, 2}. We represent 1 as `false` and 2 as `true`.
The system maps a word `w` to `w'` as follows:
- If `w` has length < 3, `w' = []`.
- If `w` begins with `false` (1), `w' = (w.drop 3) ++ [false, false]`.
- If `w` begins with `true` (2), `w' = (w.drop 3) ++ [true, true, false, true]`.

The sequence A289674 lists words belonging to cycles. It is an open question whether there exists
any word whose orbit under this iteration grows without limit.

*References:*
- [OEIS A289674](https://oeis.org/A289674)
-/

@[expose] public section

namespace OeisA289674

/-- The step function for the Post tag system described in A289674. -/
def step : List Bool → List Bool
  | false :: _ :: _ :: tail => tail ++ [false, false]
  | true :: _ :: _ :: tail => tail ++ [true, true, false, true]
  | _ => []

/-- Iterated application of the step function. -/
def iterateStep : List Bool → ℕ → List Bool
  | w, 0 => w
  | w, n + 1 => iterateStep (step w) n

/-- Conjecture that there exists a word `w` such that its orbit length is unbounded. -/
@[category research open, AMS 3]
theorem orbit_growth_unbounded : ∃ w : List Bool, ∀ B : ℕ, ∃ k : ℕ, B < (iterateStep w k).length := by
  sorry

end OeisA289674
