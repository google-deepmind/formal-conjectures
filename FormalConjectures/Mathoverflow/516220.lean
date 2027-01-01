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
# Mathoverflow 516220

Can every integer be expressed as the sum of cubes of $6$ linear polynomials in $\mathbb{Z}[x]$?

It is known that every integer is a sum of cubes of $8$ nonconstant linear polynomials in
$\mathbb{Z}[x]$, and that $6$ cubes suffice for every integer $n$ with $-1000 \le n \le 1000$.

*References:*
- [mathoverflow/516220](https://mathoverflow.net/questions/516220)
-/

@[expose] public section

open Polynomial

namespace Mathoverflow516220

/--
Is it true that for every $n \in \mathbb{Z}$ there exist $6$ nonconstant linear polynomials
$f_1, \dots, f_6 \in \mathbb{Z}[x]$ such that
$n = f_1(x)^3 + f_2(x)^3 + f_3(x)^3 + f_4(x)^3 + f_5(x)^3 + f_6(x)^3$?
-/
@[category research open, question, AMS 11]
theorem mathoverflow_516220 :
    ∀ n : ℤ, ∃ f : Fin 6 → ℤ[X], (∀ i, (f i).natDegree = 1) ∧
      ∑ i, (f i) ^ 3 = C n := by
  sorry

end Mathoverflow516220
