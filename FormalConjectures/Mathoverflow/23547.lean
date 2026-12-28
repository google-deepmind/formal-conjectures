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
# Mathoverflow 23547

Does the decimal expansion of $\pi$ contain $1000$ consecutive zeroes?

If $\pi$ is normal in base $10$, then every finite string of decimal digits occurs, so the answer
would be yes. This question is strictly weaker: it asks only for a single occurrence of one
particular string. It is not even known which decimal digits occur infinitely often in $\pi$.

*References:*
- [mathoverflow/23547](https://mathoverflow.net/questions/23547), asked by user
  [*Tony Huynh*](https://mathoverflow.net/users/2233/tony-huynh).
-/

@[expose] public section

namespace Mathoverflow23547

/-- Does the decimal expansion of $\pi$ contain $1000$ consecutive zeroes? -/
@[category research open, question, AMS 11]
theorem mathoverflow_23547 :
    ∃ n : ℕ, ∀ j : ℕ, j < 1000 → NormalNumber.digitSeq 10 Real.pi (n + j) = 0 := by
  sorry

end Mathoverflow23547
