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
# OEIS A400044

A $g$-Golomb ruler is a finite set of natural numbers $S$ such that for every $d \geq 1$, the 
number of pairs $(x, y) \in S \times S$ with $y = x + d$ is at most $g$.
The diameter of $S$ is $\max(S) - \min(S)$.
Let $a(n)$ be the least $g \geq 1$ such that there exists a $g$-Golomb ruler $S$ with 
$|S| = g + n$ and $\max(S) - \min(S) = g + 2n - 2$.
It is conjectured that $a(n) = A006463(n)$ for $n \geq 2$.

*References:*
- [OEIS A400044](https://oeis.org/A400044)
- [OEIS A006463](https://oeis.org/A006463)
-/

@[expose] public section

namespace OeisA400044

open Finset

/--
A $g$-Golomb ruler is a finite set of integers in which every positive difference occurs at most
$g$ times.
-/
def IsGolombRuler (g : ℕ) (S : Finset ℕ) : Prop :=
  ∀ d : ℕ, 1 ≤ d → (S.filter (fun x => x + d ∈ S)).card ≤ g

/-- The diameter of a nonempty finite set of natural numbers, $\max S - \min S$. -/
def diameter (S : Finset ℕ) : ℕ :=
  if h : S.Nonempty then S.max' h - S.min' h else 0

/--
$a(n)$ is the least $g$ such that some $g$-Golomb ruler with $g + n$ marks has diameter
$g + 2n - 2$.
-/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {g : ℕ | ∃ S : Finset ℕ, S.card = g + n ∧ diameter S = g + 2 * n - 2 ∧ IsGolombRuler g S}

/--
A006463: if $n = \binom{m+1}{2} + r$ with $0 \le r \le m$, then
$A006463(n) = \frac{1}{3} m (m^2 + 3r - 1)$.
-/
def a006463 (n : ℕ) : ℕ :=
  let m := Nat.find (p := fun m => n < (m + 1) * (m + 2) / 2)
    ⟨n, Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (Nat.le_div_iff_mul_le (by norm_num) |>.mpr (by nlinarith))⟩
  let r := n - m * (m + 1) / 2
  m * (m ^ 2 + 3 * r - 1) / 3

/-- Conjecture: $a(n) = A006463(n)$ for $n \ge 2$. -/
@[category research open, AMS 5 11]
theorem oeis_a400044_conjecture : ∀ n : ℕ, 2 ≤ n → a n = a006463 n := by
  sorry

end OeisA400044
