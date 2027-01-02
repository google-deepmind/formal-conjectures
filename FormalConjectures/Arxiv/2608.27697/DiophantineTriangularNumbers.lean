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
# Diophantine pairs of triangular numbers

A $D(n)$ pair of triangular numbers is a pair of positive triangular numbers $T_a$ and $T_b$, with
$T_k = k \cdot (k + 1) / 2$, such that $T_a \cdot T_b + n$ is a perfect square. Following §3 of the
paper, $n$ is an arbitrary integer and the two entries may be equal: for $n = 7$, $a = b = 2$ gives
$T_2 \cdot T_2 + 7 = 16$.

The paper shows that no $D(n)$ triangular pair exists when $n \equiv 2$ or $5 \pmod{9}$, since the
residues of $T_a \cdot T_b + n$ modulo $9$ are then never squares. A search over $1 \le a \le 10^5$
finds no such pair for the sporadic values $n = 12, 17, 42$, which are not explained by a congruence
obstruction. The authors conjecture that infinitely many such values of $n$ exist.

*Reference:* [arxiv/2608.27697](https://arxiv.org/abs/2608.27697)
**Diophantine m-tuples of Triangular Numbers**
by *Sounak Bagchi and Christian Zhou-Zheng*
-/

@[expose] public section

namespace Arxiv.«2608.27697»

/-- The integer `n` admits a $D(n)$ pair of triangular numbers: two positive triangular numbers
$T_a$ and $T_b$, not necessarily distinct, whose product plus `n` equals a positive perfect
square $s^2$. The equation is evaluated in $\mathbb{Z}$. -/
def HasTriangularPair (n : ℤ) : Prop :=
  ∃ a b : ℕ, ∃ s : ℤ, 0 < a ∧ 0 < b ∧ 0 < s ∧
    (Nat.triangular a : ℤ) * (Nat.triangular b : ℤ) + n = s ^ 2

/--
**Sporadic values (Conjecture 12).** There are infinitely many integers
$n \not\equiv 2, 5 \pmod{9}$ for which no $D(n)$ pair of triangular numbers exists.

The conjecture holds: Brown gave a Lean proof, registered as
[PALOMAR-2026-12-21-000069](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-21-000069).
-/
@[category research solved, AMS 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-21-000069"]
theorem infinite_sporadic_no_triangular_pair :
    {n : ℤ | n % 9 ≠ 2 ∧ n % 9 ≠ 5 ∧ ¬ HasTriangularPair n}.Infinite := by
  sorry

end Arxiv.«2608.27697»
