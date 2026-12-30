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
# OEIS A330777

A number $k$ is in this sequence if $k$ and $Lucas(k)$ have the same number of divisors.
The Lucas sequence $L_n$ is defined by $L_0 = 2, L_1 = 1, L_{n+2} = L_{n+1} + L_n$.
It is conjectured that every term $k > 1$ of the sequence is of the form $2^a \cdot p$ for some
$a \geq 0$ and prime $p$. The number $k = 1$ is a term of the sequence but is not of this form
since 1 is not prime and the standard definition of $2^a \cdot p$ usually implies $p$ is prime.

*References:*
- [OEIS A330777](https://oeis.org/A330777)
-/

@[expose] public section

namespace OeisA330777

/-- Lucas numbers $L_n$ defined by $L_0 = 2, L_1 = 1, L_{n+2} = L_{n+1} + L_n$. -/
def lucas : ℕ → ℕ
  | 0 => 2
  | 1 => 1
  | n + 2 => lucas (n + 1) + lucas n

/--
The set of terms $k$ such that the number of divisors of $k$ equals the number of divisors
of the $k$-th Lucas number.
-/
def is_a330777 (k : ℕ) : Prop :=
  Nat.card (Nat.divisors k) = Nat.card (Nat.divisors (lucas k))

/--
Conjecture: Every term $k > 1$ of the sequence A330777 is of the form $2^a \cdot p$
for some $a \in \mathbb{N}$ and prime $p$.
-/
@[category research open, AMS 11]
theorem term_eq_pow_two_mul_prime :
    ∀ k : ℕ, 1 < k → is_a330777 k → ∃ a p : ℕ, p.Prime ∧ k = 2 ^ a * p := by
  sorry

end OeisA330777
