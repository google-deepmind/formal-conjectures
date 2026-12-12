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
# Terai's conjecture on exponential Diophantine equations

For fixed coprime bases $a,b,c > 1$, the equation $a^x+b^y=c^z$ is conjectured
to have at most one solution with all three exponents greater than one.

*Reference:* Y. Fujita, M. Le and N. Terai,
[A note on the number of solutions of ternary purely exponential Diophantine equations](https://www.cambridge.org/core/journals/bulletin-of-the-australian-mathematical-society/article/abs/note-on-the-number-of-solutions-of-ternary-purely-exponential-diophantine-equations/232E20794AC0C9F65371D89C9CCC0DF9),
Bull. Aust. Math. Soc. 107 (2023), 53 ff..
-/

@[expose] public section

namespace Terai

/-- The exponent triples with $x,y,z>1$ satisfying $a^x+b^y=c^z$. -/
def solutions (a b c : ℕ) : Set (ℕ × ℕ × ℕ) :=
  {t | 1 < t.1 ∧ 1 < t.2.1 ∧ 1 < t.2.2 ∧ a ^ t.1 + b ^ t.2.1 = c ^ t.2.2}

/-- For fixed pairwise coprime bases greater than one, at most one exponent triple solves
$a^x+b^y=c^z$ with $x,y,z>1$. -/
@[category research open, AMS 11]
theorem terai_conjecture (a b c : ℕ) (ha : 1 < a) (hb : 1 < b) (hc : 1 < c)
    (hab : a.Coprime b) (hac : a.Coprime c) (hbc : b.Coprime c) :
    (solutions a b c).Subsingleton := by
  sorry

@[category test, AMS 11]
theorem four_two_two_mem : (4, 2, 2) ∈ solutions 2 3 5 := by
  norm_num [solutions]

/-- The same bases satisfy $2+3=5$, but exponents equal to one are excluded. -/
@[category test, AMS 11]
theorem one_one_one_excluded :
    (2 : ℕ) ^ 1 + 3 ^ 1 = 5 ^ 1 ∧ (1, 1, 1) ∉ solutions 2 3 5 := by
  norm_num [solutions]

@[category test, AMS 11]
theorem five_two_four_mem : (5, 2, 4) ∈ solutions 2 7 3 := by
  norm_num [solutions]

end Terai
