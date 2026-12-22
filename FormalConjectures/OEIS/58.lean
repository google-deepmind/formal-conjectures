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
# Sylvester's sequence

*Sylvester's sequence* is defined by $s_0 = 2$ and $s_{n+1} = s_n^2 - s_n + 1$. Equivalently,
$s_{n+1} = 1 + \prod_{i=0}^{n} s_i$. The sequence begins
$$2, 3, 7, 43, 1807, 3263443, 10650056950807, \ldots$$
Any two distinct terms are coprime.

It is an open problem whether every term of Sylvester's sequence is squarefree. All terms below
$2.5 \cdot 10^{15}$ are squarefree, and no prime below $10^{10}$ is known whose square divides a
term of the sequence.

*References:*
- [OEIS A000058](https://oeis.org/A000058)
- [Wikipedia, Sylvester's sequence](https://en.wikipedia.org/wiki/Sylvester%27s_sequence)
- [OEIS A091335](https://oeis.org/A091335)
-/

@[expose] public section

namespace OeisA58

/--
*Sylvester's sequence* $s_0 = 2$, $s_{n+1} = s_n^2 - s_n + 1$ (OEIS A000058).
-/
def sylvester : ℕ → ℕ
  | 0 => 2
  | n + 1 => sylvester n ^ 2 - sylvester n + 1

/--
**Squarefreeness of Sylvester's sequence.** Is every term of Sylvester's sequence squarefree?
-/
@[category research open, question, AMS 11]
theorem sylvester_squarefree : ∀ n : ℕ, Squarefree (sylvester n) := by
  sorry

/-- $s_0 = 2$. -/
@[category test, AMS 11]
theorem sylvester_zero : sylvester 0 = 2 := rfl

/-- $s_3 = 43$. -/
@[category test, AMS 11]
theorem sylvester_three : sylvester 3 = 43 := rfl

/-- $s_4 = 1807$. -/
@[category test, AMS 11]
theorem sylvester_four : sylvester 4 = 1807 := rfl

/-- $s_5 = 3263443$. -/
@[category test, AMS 11]
theorem sylvester_five : sylvester 5 = 3263443 := rfl

/-- $s_0 = 2$ is squarefree. -/
@[category test, AMS 11]
theorem squarefree_sylvester_zero : Squarefree (sylvester 0) :=
  Nat.prime_two.squarefree

/-- $s_4 = 1807 = 13 \cdot 139$ is squarefree. -/
@[category test, AMS 11]
theorem squarefree_sylvester_four : Squarefree (sylvester 4) := by
  rw [sylvester_four, show (1807 : ℕ) = 13 * 139 by norm_num]
  exact (Nat.squarefree_mul (by decide)).2
    ⟨(by norm_num : Nat.Prime 13).squarefree, (by norm_num : Nat.Prime 139).squarefree⟩

/-- $s_5 = 3263443$ is prime, hence squarefree. -/
@[category test, AMS 11]
theorem squarefree_sylvester_five : Squarefree (sylvester 5) := by
  rw [sylvester_five]
  exact (by norm_num : Nat.Prime 3263443).squarefree

/-- $s_6 = 10650056950807$. -/
@[category test, AMS 11]
theorem sylvester_six : sylvester 6 = 10650056950807 := rfl

/-- $s_6 = 10650056950807 = 547 \cdot 607 \cdot 1033 \cdot 31051$ is squarefree. -/
@[category test, AMS 11]
theorem squarefree_sylvester_six : Squarefree (sylvester 6) := by
  rw [sylvester_six, show (10650056950807 : ℕ) = 547 * (607 * (1033 * 31051)) by norm_num]
  refine (Nat.squarefree_mul (by decide)).2 ⟨(by norm_num : Nat.Prime 547).squarefree, ?_⟩
  refine (Nat.squarefree_mul (by decide)).2 ⟨(by norm_num : Nat.Prime 607).squarefree, ?_⟩
  exact (Nat.squarefree_mul (by decide)).2
    ⟨(by norm_num : Nat.Prime 1033).squarefree, (by norm_num : Nat.Prime 31051).squarefree⟩

/-- Consecutive terms of Sylvester's sequence are coprime: $s_3 = 43$ and $s_4 = 1807$. -/
@[category test, AMS 11]
theorem coprime_sylvester_three_four : Nat.Coprime (sylvester 3) (sylvester 4) := by
  decide

end OeisA58
