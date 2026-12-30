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
# Mathoverflow 512367

Are there integers $n\ge 2$ and $x,y,z\ge 2$ satisfying
$$x^{x^n}y^{y^n}=z^{z^n}?$$
For $n=1$, nontrivial solutions exist. The equation is equivalent to asking whether
$X^XY^Y=Z^Z$ has a solution in which $X$, $Y$, and $Z$ are all perfect $n$th powers.

*References:*
- [mathoverflow/512367](https://mathoverflow.net/questions/512367), asked by user
  [*ikegaku*](https://mathoverflow.net/users/573123/ikegaku).
-/

@[expose] public section

namespace Mathoverflow512367

/-- Are there integers $n\ge 2$ and $x,y,z\ge 2$ such that
$x^{x^n}y^{y^n}=z^{z^n}$? -/
@[category research open, question, AMS 11]
theorem mathoverflow_512367 :
    ∃ n x y z : ℕ, 2 ≤ n ∧ 2 ≤ x ∧ 2 ≤ y ∧ 2 ≤ z ∧
      x ^ (x ^ n) * y ^ (y ^ n) = z ^ (z ^ n) := by
  sorry

end Mathoverflow512367
