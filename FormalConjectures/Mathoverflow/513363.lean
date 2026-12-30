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
# Mathoverflow 513363: Singularity of the Conway nim-multiplication table

Conway's nim-multiplication is defined recursively by
$$a\otimes b=\operatorname{mex}\{(a'\otimes b)\oplus(a\otimes b')\oplus(a'\otimes b'):
0\le a'<a,\ 0\le b'<b\},$$
where $\oplus$ is bitwise exclusive or and $\operatorname{mex}$ is the least missing nonnegative
integer. Let $M_n$ be the integer matrix with entries $i\otimes j$ for $1\le i,j\le n$,
interpreted as ordinary integers.

*References:*
- [mathoverflow/513363](https://mathoverflow.net/questions/513363).
- Asked by [*Philip Weiss*](https://mathoverflow.net/users/477593/philip-weiss).
-/

@[expose] public section

namespace Mathoverflow513363

/-- Conway's nim-multiplication of natural numbers. -/
noncomputable def nimMul (a b : ℕ) : ℕ :=
  sInf {z : ℕ | ∀ a' : Fin a, ∀ b' : Fin b,
    z ≠ Nat.xor (Nat.xor (nimMul a' b) (nimMul a b')) (nimMul a' b')}
termination_by a + b
decreasing_by all_goals omega

/-- The integer matrix $(i\otimes j)_{1\le i,j\le n}$. -/
noncomputable def M (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => (nimMul (i + 1) (j + 1) : ℤ)

/-- The matrix $M_n$ is nonsingular for all $1162\le n\le 65538$, and the next singular
interval is exactly $[65539,131068]$. -/
@[category research open, AMS 11 15 91]
theorem mathoverflow_513363 :
    (∀ n : ℕ, 1162 ≤ n → n ≤ 65538 → (M n).det ≠ 0) ∧
    (∀ n : ℕ, 65539 ≤ n → n ≤ 131068 → (M n).det = 0) ∧
    (M 131069).det ≠ 0 := by
  sorry

end Mathoverflow513363
