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
# Mathoverflow 513151

Let $a_1=1$ and $a_{n+1}=a_n+\varphi(a_n)$, where $\varphi$ is Euler's totient function.
Are there infinitely many indices $n$ for which $a_n$ is squarefree? The sequence begins
$1,2,3,5,9,15,23,45,69,113,\dots$.

*References:*
- [mathoverflow/513151](https://mathoverflow.net/questions/513151), asked by user
  [*Budou*](https://mathoverflow.net/users/595046/budou).
- [A074693](https://oeis.org/A074693)
-/

@[expose] public section

namespace Mathoverflow513151

/-- The sequence $a_1=1$, $a_{n+1}=a_n+\varphi(a_n)$. The value at index $0$ is also set to $1$
and is not used. -/
def a : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | n + 2 => a (n + 1) + Nat.totient (a (n + 1))

/-- Are there infinitely many indices $n\ge 1$ for which $a_n$ is squarefree? -/
@[category research open, question, AMS 11]
theorem mathoverflow_513151 :
    {n : ℕ | 0 < n ∧ Squarefree (a n)}.Infinite := by
  sorry

/-- The first five terms of the sequence. -/
@[category test, AMS 11]
theorem mathoverflow_513151.test_initial : (List.range 5).map (fun n => a (n + 1)) =
    [1, 2, 3, 5, 9] := by
  decide

end Mathoverflow513151
