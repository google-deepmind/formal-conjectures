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
# Mathoverflow 321823: Universality of ten sums of three quadratic polynomials

Zhi-Wei Sun conjectured that ten specific sums
$\frac{x(ax+b)}{2}+\frac{y(cy+d)}{2}+\frac{z(ez+f)}{2}$ represent every natural number
when $x,y,z$ range over the natural numbers.

*References:*
- [mathoverflow/321823](https://mathoverflow.net/questions/321823).
- Asked by [*Zhi-Wei Sun*](https://mathoverflow.net/users/124654/zhi-wei-sun).
- Zhi-Wei Sun, *Universal sums of three quadratic polynomials*,
  [arXiv:1502.03056](https://arxiv.org/abs/1502.03056), Conjecture 1.2.
-/

@[expose] public section

namespace Mathoverflow321823

/-- The tuple $(a,b,c,d,e,f)$ is universal over $\mathbb{N}$ if every natural number equals
$\frac{x(ax+b)}{2}+\frac{y(cy+d)}{2}+\frac{z(ez+f)}{2}$ for some natural numbers $x,y,z$. -/
def IsUniversal (t : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) : Prop :=
  let (a, b, c, d, e, f) := t
  ∀ n : ℕ, ∃ x y z : ℕ,
    (n : ℚ) = (x : ℚ) * ((a : ℚ) * x + b) / 2 +
      (y : ℚ) * ((c : ℚ) * y + d) / 2 + (z : ℚ) * ((e : ℚ) * z + f) / 2

/-- All ten tuples listed by Sun are universal over $\mathbb{N}$. -/
@[category research open, AMS 11]
theorem mathoverflow_321823 :
    ∀ t ∈ ([
      (4, 0, 2, 0, 1, 3), (4, 0, 2, 0, 1, 5), (4, 0, 2, 6, 1, 1),
      (4, 0, 2, 6, 2, 0), (4, 4, 2, 0, 1, 3), (4, 8, 2, 0, 1, 1),
      (4, 8, 2, 0, 1, 3), (4, 12, 2, 0, 1, 1), (6, 0, 2, 0, 1, 3),
      (6, 6, 2, 0, 1, 3)] : List (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ)),
      IsUniversal t := by
  sorry

end Mathoverflow321823
