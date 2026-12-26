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
# Mathoverflow 432432: Powerful values of $z^3+1$

An integer is powerful if every prime dividing it also has its square dividing it.
Schinzel and Tijdeman conjectured that an integer polynomial with at least three simple zeros
takes powerful values at only finitely many integers. The polynomial $z^3+1$ takes powerful
values at $z=-1,0,2,23$. Bogdan Grechuk asked whether there are any other such integers.

Here an integer is powerful when its absolute value is powerful. This agrees with the divisibility
definition, and includes $0$, which is divisible by every integer.

*References:*
- [mathoverflow/432432](https://mathoverflow.net/questions/432432).
- Asked by [*Bogdan Grechuk*](https://mathoverflow.net/users/89064/bogdan-grechuk).
- A. Schinzel and R. Tijdeman, *On the equation $y^m=P(x)$*, Acta Arithmetica 31 (1976), 199–204.
-/

@[expose] public section

namespace Mathoverflow432432

/-- Is there an integer $z$ other than $-1$, $0$, $2$ and $23$ such that $z^3+1$ is powerful? -/
@[category research open, question, AMS 11]
theorem mathoverflow_432432 :
    ∃ z : ℤ, z ≠ -1 ∧ z ≠ 0 ∧ z ≠ 2 ∧ z ≠ 23 ∧ (z ^ 3 + 1).natAbs.Powerful := by
  sorry

end Mathoverflow432432
