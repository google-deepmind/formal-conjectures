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
# Mathoverflow 387042: Solutions of two exponential Diophantine equations

Zhi-Wei Sun considered the equation $x^y y^z=z^x$ in integers $x,y,z\ge 2$. There are infinitely
many solutions with $x=z$. Sun conjectured that there are exactly seven solutions with $x\ne z$.

Sun also conjectured that the equation $w^x+x^y+y^z=z^w$ in positive integers $w,x,y,z$ with
$w+y>2$ has exactly three solutions, and verified this for all variables at most $256$.

*References:*
- [mathoverflow/387042](https://mathoverflow.net/questions/387042).
- Asked by [*Zhi-Wei Sun*](https://mathoverflow.net/users/124654/zhi-wei-sun).
-/

@[expose] public section

namespace Mathoverflow387042

/-- The only solutions of $x^y y^z=z^x$ in integers $x,y,z\ge 2$ with $x\ne z$ are
$(8,2,2)$, $(9,3,3)$, $(4,2,8)$, $(16,4,32)$, $(128,64,32)$, $(512,256,32)$ and
$(686,392,98)$. -/
@[category research open, AMS 11]
theorem mathoverflow_387042 :
    ∀ x y z : ℕ, 2 ≤ x → 2 ≤ y → 2 ≤ z → x ≠ z →
      (x ^ y * y ^ z = z ^ x ↔
        (x, y, z) ∈ ({(8, 2, 2), (9, 3, 3), (4, 2, 8), (16, 4, 32),
          (128, 64, 32), (512, 256, 32), (686, 392, 98)} : Set (ℕ × ℕ × ℕ))) := by
  sorry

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
