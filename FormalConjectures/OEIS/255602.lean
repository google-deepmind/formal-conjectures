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
# OEIS A255602

Numbers $k$ which are odd and squarefree and have the property that $k$ is either a prime number
or for every prime $p$ dividing $k$, $p+1$ is not divisible by any of the other prime factors of $k$.
It is not known whether every number in this sequence divides at least one Lucas-Carmichael number.

*References:*
- [OEIS A255602](https://oeis.org/A255602)
-/

@[expose] public section

namespace OeisA255602

/-- A number $n$ is a Lucas-Carmichael number if it is odd, squarefree, composite, greater than 1,
and for every prime $p$ dividing $n$, $p+1$ divides $n+1$. -/
def IsLucasCarmichael (n : ℕ) : Prop :=
  Odd n ∧ Squarefree n ∧ ¬n.Prime ∧ 1 < n ∧ ∀ p, p.Prime → p ∣ n → (p + 1) ∣ (n + 1)

/-- A number $k$ belongs to the sequence A255602 if it is odd, squarefree, and for every pair of
distinct prime factors $p, q$ of $k$, $q$ does not divide $p+1$. -/
def InSeq (k : ℕ) : Prop :=
  Odd k ∧ Squarefree k ∧ ∀ p q, p.Prime → q.Prime → p ∣ k → q ∣ k → p ≠ q → ¬(q ∣ (p + 1))

/-- It is not known whether every number in the sequence A255602 divides at least one
Lucas-Carmichael number. -/
@[category research open, AMS 11]
theorem divides_lucas_carmichael : ∀ k : ℕ, InSeq k → ∃ n, IsLucasCarmichael n ∧ k ∣ n := by
  sorry

end OeisA255602
