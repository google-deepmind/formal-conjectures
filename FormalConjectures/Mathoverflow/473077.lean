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
# Mathoverflow 473077

Consider the map on natural numbers that sends $n$ to $n/2$ if $n$ is even and to $7n + 1$ if
$n$ is odd. Does the orbit of $7$ under this map tend to infinity?

*References:*
- [mathoverflow/473077](https://mathoverflow.net/questions/473077), asked by user
  [*pie*](https://mathoverflow.net/users/505532/pie).
-/

@[expose] public section

namespace Mathoverflow473077

/-- The $7n + 1$ Collatz-type map. -/
def step (n : ℕ) : ℕ :=
  if Even n then n / 2 else 7 * n + 1

/-- Does the orbit of $7$ under the $7n + 1$ map tend to infinity? -/
@[category research open, question, AMS 11 37]
theorem mathoverflow_473077 :
    Filter.Tendsto (fun k : ℕ => step^[k] 7) Filter.atTop Filter.atTop := by
  sorry

@[category test, AMS 11]
theorem initial_steps : step 7 = 50 ∧ step 50 = 25 ∧ step 25 = 176 := by
  decide

end Mathoverflow473077
