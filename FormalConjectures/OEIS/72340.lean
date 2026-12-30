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
# OEIS A072340

The sequence defined by starting with $n/3$ and repeatedly applying the map 
$f(x) = x \cdot \lceil x \rceil$. It is conjectured that for any $n \in \mathbb{N}^+$, 
there exists an iterate that results in an integer.

*References:*
- [OEIS A072340](https://oeis.org/A072340)
-/

@[expose] public section

namespace OeisA072340

/-- The map $f(x) = x \cdot \lceil x \rceil$ defined on rational numbers. -/
def f (x : Rat) : Rat := x * (Int.ceil x : Rat)

/-- 
Conjecture that for every $n \in \mathbb{N}^+$, the orbit of $n/3$ under $f$
eventually hits an integer.
-/
@[category research open, AMS 11 37]
theorem reaches_integer : ∀ n : ℕ, 0 < n → ∃ i : ℕ, ∃ z : ℤ,
    (f^[i]) ((n : ℚ) / 3) = (z : ℚ) := by
  sorry

end OeisA072340
