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
# Mathoverflow 387042: Solutions of an exponential Diophantine equation

Zhi-Wei Sun conjectured that the equation $w^x+x^y+y^z=z^w$ in positive integers $w,x,y,z$ with
$w+y>2$ has exactly three solutions, and verified this for all variables at most $256$.

*References:*
- [mathoverflow/387042](https://mathoverflow.net/questions/387042).
- Asked by [*Zhi-Wei Sun*](https://mathoverflow.net/users/124654/zhi-wei-sun).
-/

@[expose] public section

namespace Mathoverflow387042

/-- The only solutions of $w^x+x^y+y^z=z^w$ in positive integers $w,x,y,z$ with $w+y>2$ are
$(2,1,1,2)$, $(3,1,2,2)$ and $(4,3,2,3)$. -/
@[category research open, AMS 11]
theorem mathoverflow_387042.variants.sum :
    ∀ w x y z : ℕ, 0 < w → 0 < x → 0 < y → 0 < z → 2 < w + y →
      (w ^ x + x ^ y + y ^ z = z ^ w ↔
        (w, x, y, z) = (2, 1, 1, 2) ∨ (w, x, y, z) = (3, 1, 2, 2) ∨
          (w, x, y, z) = (4, 3, 2, 3)) := by
  sorry

end Mathoverflow387042
