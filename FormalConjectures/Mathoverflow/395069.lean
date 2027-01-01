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
# Mathoverflow 395069

Is the sequence $\pi (2n+1)!$, for $n = 1, 2, 3, \dots$, equidistributed modulo $1$?
The author conjectures that it is. A weaker conjecture is that the fractional parts
$\{\pi (2n+1)!\}$ do not tend to $1$.

*References:*
- [mathoverflow/395069](https://mathoverflow.net/questions/395069), asked by user
  [*Kavan Prajapati*](https://mathoverflow.net/users/197247/kavan-prajapati).
-/

@[expose] public section

namespace Mathoverflow395069

open Filter

/-- **Conjecture.** The sequence $\pi (2n+1)!$, for $n \ge 1$, is equidistributed modulo $1$. -/
@[category research open, AMS 11]
theorem mathoverflow_395069 :
    IsEquidistributedModuloOne
      (fun n : ℕ => Real.pi * ((2 * (n + 1) + 1).factorial : ℝ)) := by
  sorry

/-- The weaker conjecture: the fractional parts of $\pi (2n+1)!$ do not tend to $1$. -/
@[category research open, AMS 11]
theorem mathoverflow_395069.variants.not_tendsto_one :
    ¬ Tendsto (fun n : ℕ => Int.fract (Real.pi * ((2 * n + 1).factorial : ℝ)))
      atTop (nhds 1) := by
  sorry

end Mathoverflow395069
