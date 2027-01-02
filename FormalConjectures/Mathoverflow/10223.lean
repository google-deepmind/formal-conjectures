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
# Mathoverflow 10223

Is there an integer $n$ with infinitely many representations $n = 2q - p$, where $p$ and $q$
are primes?

The Hardy–Littlewood prime tuples conjecture implies that every odd $n$ has infinitely many
such representations. The case $n = -1$ is closely related to Sophie Germain primes.

*References:*
- [mathoverflow/10223](https://mathoverflow.net/questions/10223), asked by user
  [*Manuel Silva*](https://mathoverflow.net/users/1019/manuel-silva).
-/

@[expose] public section

namespace Mathoverflow10223

/-- Is there an integer $n$ such that $n = 2q - p$ for infinitely many pairs of primes
$(p,q)$? -/
@[category research open, question, AMS 11]
theorem mathoverflow_10223 :
    ∃ n : ℤ, {x : ℕ × ℕ | x.1.Prime ∧ x.2.Prime ∧
      n = 2 * (x.2 : ℤ) - (x.1 : ℤ)}.Infinite := by
  sorry

end Mathoverflow10223
