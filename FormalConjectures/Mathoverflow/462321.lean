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
# Mathoverflow 462321

Consider the map on natural numbers that sends $n$ to $n/2$ if $n$ is even and to $5n + 1$ if
$n$ is odd. Does the orbit of $7$ under this map tend to infinity?

*References:*
- [mathoverflow/462321](https://mathoverflow.net/questions/462321), asked by user
  [*Riemann*](https://mathoverflow.net/users/394725/riemann).
-/

@[expose] public section

namespace Mathoverflow462321

/-- The $5n + 1$ Collatz-type map. -/
def step (n : ℕ) : ℕ :=
  if Even n then n / 2 else 5 * n + 1

/-- Does the orbit of $7$ under the $5n + 1$ map tend to infinity? -/
@[category research open, question, AMS 11 37]
theorem mathoverflow_462321 :
    Filter.Tendsto (fun k : ℕ => step^[k] 7) Filter.atTop Filter.atTop := by
  sorry

@[category test, AMS 11]
theorem initial_steps : step 7 = 36 ∧ step 36 = 18 ∧ step 18 = 9 := by
  decide

end Mathoverflow462321
