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
# OEIS A259934

An infinite sequence starting with $a(0)=0$ such that $d(a(n)) = a(n) - a(n-1)$ for all $n \geq 1$,
where $d(k)$ denotes the number of divisors of $k$ (OEIS A000005). This is equivalent to
$a(n+1) = a(n) + d(a(n+1))$. Numerical evidence suggests that the sequence is unique.

*References:*
- [OEIS A259934](https://oeis.org/A259934)
-/

@[expose] public section

namespace OeisA259934

open Nat

/-- The property defining the sequence $a(n)$ in OEIS A259934. -/
def IsA259934 (a : ℕ → ℕ) : Prop :=
  a 0 = 0 ∧ ∀ n : ℕ, a (n + 1) = a n + (Nat.divisors (a (n + 1))).card

/-- 
Conjecture: The sequence defined by $a(0)=0$ and $a(n+1) - a(n) = d(a(n+1))$ is unique.
-/
@[category research open, AMS 11]
theorem is_unique : ∀ a b : ℕ → ℕ, IsA259934 a → IsA259934 b → a = b := by
  sorry

end OeisA259934
