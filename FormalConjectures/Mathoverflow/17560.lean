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

/-! # Mathoverflow 17560


*Reference:* [mathoverflow/17560](https://mathoverflow.net/questions/17560)
asked by user [Alon-Amit](https://mathoverflow.net/users/25/alon-amit)
-/

@[expose] public section

namespace Mathoverflow17560

/--
If $2^x$ and $3^x$ are integers, then $x$ must be an integer.
-/
@[category research open, AMS 11 13]
theorem mathoverflow_17560 {x : ℝ} (hx : ∃ m : ℕ, (2 : ℝ) ^ x = m) (hx' : ∃ m : ℕ, (3 : ℝ) ^ x = m) :
    ∃ m : ℕ, x = m := by
  sorry

/--
If for each natural number $n$ the number $n^x$ is an integer then $x$ must also be an integer.
-/
@[category textbook, AMS 11 13, formal_proof using lean4 at
  "https://github.com/ToolsEnabled-Inc/formal-conjectures/blob/9a3f51f99a23aa0ff8bfd6d96c944d47a65352cf/HaloProofs/mathoverflow17560_all_nats.lean#L96"]
theorem mathoverflow_17560.variants.all_nats {x : ℝ} (hx : ∀ n : ℕ, ∃ m : ℕ, (n : ℝ) ^ x = m) :
    ∃ m : ℕ, x = m := by
  sorry

/--
If $2^x$, $3^x$ and $5^x$ are integers, then $x$ must be an integer.
-/
@[category textbook, AMS 11 13]
theorem mathoverflow_17560.variants.with_5 {x : ℝ} (hx : ∃ m : ℕ, (2 : ℝ) ^ x = m)
    (hx' : ∃ m : ℕ, (3 : ℝ) ^ x = m) (hx'' : ∃ m : ℕ, (5 : ℝ) ^ x = m) : ∃ m : ℕ, x = m := by
  sorry
end Mathoverflow17560
-- TODO(Paul-Lez): add the implications
