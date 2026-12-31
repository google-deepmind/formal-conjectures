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
# Mathoverflow 13444

Are there infinitely many primes $p$ such that $p^2$ divides $2^n + 3$ for some natural
number $n$?

*References:*
- [mathoverflow/13444](https://mathoverflow.net/questions/13444), asked by user
  [*user3645*](https://mathoverflow.net/users/3645/user3645).
-/

@[expose] public section

namespace Mathoverflow13444

/-- Are there infinitely many primes whose square divides $2^n + 3$ for some $n \in \mathbb{N}$? -/
@[category research open, question, AMS 11]
theorem mathoverflow_13444 :
    {p : ℕ | p.Prime ∧ ∃ n : ℕ, p ^ 2 ∣ 2 ^ n + 3}.Infinite := by
  sorry

end Mathoverflow13444
