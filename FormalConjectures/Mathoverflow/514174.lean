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
# Mathoverflow 514174: Prime factors of three times a power of two minus one modulo eight

Let $A$ be the set of positive integers $n$ such that every prime factor of $3\cdot 2^n-1$
is congruent to $1$ or $7$ modulo $8$. The source asks about the size of
$A(x)=|A\cap[1,x]|$ and, in particular, whether $A$ is infinite.

*References:*
- [mathoverflow/514174](https://mathoverflow.net/questions/514174).
- Asked by [*user597181*](https://mathoverflow.net/users/597181/user597181).
-/

@[expose] public section

namespace Mathoverflow514174

/-- The positive integers $n$ for which every prime factor of $3\cdot 2^n-1$ is congruent to
$1$ or $7$ modulo $8$. -/
def A : Set ℕ :=
  {n | 0 < n ∧ ∀ p : ℕ, p.Prime → p ∣ 3 * 2 ^ n - 1 → p % 8 = 1 ∨ p % 8 = 7}

/-- Are there infinitely many positive integers $n$ such that every prime factor of
$3\cdot 2^n-1$ is congruent to $\pm 1$ modulo $8$? -/
@[category research open, question, AMS 11]
theorem mathoverflow_514174 : A.Infinite := by
  sorry

end Mathoverflow514174
