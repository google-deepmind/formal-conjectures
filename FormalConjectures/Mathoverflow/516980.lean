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

/-! # Mathoverflow 516980

Let $q_n$ be the $n$-th positive squarefree integer (where $q_1 = 1, q_2 = 2, q_3 = 3, q_4 = 5, \dots$).
It is asked whether $q_n - n$ is prime for infinitely many $n \in \mathbb{N}_{\geq 1}$.

MathOverflow 516980 also asks the stronger question of whether
$\#\{1 \le n \le N : q_n - n \text{ is prime}\} \sim \frac{N}{\log N}$ as $N \to \infty$,
where repeated values are counted separately.

*References:*
- [mathoverflow/516980](https://mathoverflow.net/questions/516980), asked by user
  [*Sergiu Alexandru Bîsceanu*](https://mathoverflow.net/users/470548/sergiu-alexandru-b%c3%aesceanu).
-/

@[expose] public section

namespace Mathoverflow516980

/-- The set of $n \geq 1$ such that $q_n - n$ is prime is infinite. -/
@[category research open, question, AMS 11]
theorem mathoverflow_516980 :
    Set.Infinite {n : ℕ | 1 ≤ n ∧ Nat.Prime (Nat.nth Squarefree (n - 1) - n)} := by
  sorry

/--
MathOverflow 516980 also asks whether $\#\{1 \le n \le N : q_n - n \text{ is prime}\} \sim
\frac{N}{\log N}$ as $N \to \infty$, counting repeated values separately.
-/
@[category research open, question, AMS 11]
theorem mathoverflow_516980.variants.asymptotic :
    Asymptotics.IsEquivalent Filter.atTop
      (fun N : ℕ => (((Finset.Icc 1 N).filter
        (fun n => Nat.Prime (Nat.nth Squarefree (n - 1) - n))).card : ℝ))
      (fun N : ℕ => (N : ℝ) / Real.log N) := by
  sorry

end Mathoverflow516980
