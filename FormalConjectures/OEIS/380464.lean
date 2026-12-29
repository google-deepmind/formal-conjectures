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
# OEIS A380464

Let $A005245(n)$ be the integer complexity of $n$, defined as the smallest number of copies of 1 
needed to represent $n$ using addition and multiplication. 
OEIS A380464 lists integers $k$ such that there exists some $m$ where $A005245(m \cdot k) < A005245(k)$.
It is a conjecture that the set of such $k$ is infinite.

*References:*
- [OEIS A380464](https://oeis.org/A380464)
- [OEIS A005245](https://oeis.org/A005245)
-/

@[expose] public section

namespace OeisA380464

/-- Inductive definition of integer complexity. -/
inductive Complexity : ℕ → ℕ → Prop
  | one : Complexity 1 1
  | add {m n a b} : Complexity m a → Complexity n b → Complexity (m + n) (a + b)
  | mul {m n a b} : Complexity m a → Complexity n b → Complexity (m * n) (a + b)

/-- The integer complexity of $n$ is the minimum $c$ such that Complexity $n$ $c$ holds. -/
noncomputable def complexity (n : ℕ) : ℕ :=
  sInf {c | Complexity n c}

/-- The conjecture states that there are infinitely many $k$ such that 
there exists $m$ with complexity $(m \cdot k) <$ complexity $k$. -/
@[category research open, question, AMS 11]
theorem conjecture_oeis_a380464 :
    Set.Infinite {k : ℕ | 0 < k ∧ ∃ m : ℕ, 1 < m ∧ complexity (m * k) < complexity k} := by
  sorry

end OeisA380464
