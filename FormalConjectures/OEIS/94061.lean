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
# OEIS A094061

The number of $n$-move paths of a king starting and ending at the origin of an infinite 
chessboard $\mathbb{Z} \times \mathbb{Z}$. A king moves to any of the 8 adjacent squares 
(horizontally, vertically, or diagonally).

*References:*
- [OEIS A094061](https://oeis.org/A094061)
-/

@[expose] public section

namespace OeisA094061

/-- The eight possible moves of a king on the integer lattice. -/
def kingSteps : Finset (ℤ × ℤ) :=
  (({-1, 0, 1} : Finset ℤ) ×ˢ ({-1, 0, 1} : Finset ℤ)).erase (0, 0)

/-- A single king move. -/
abbrev KingStep : Type := {s : ℤ × ℤ // s ∈ kingSteps}

/-- The number of $n$-move paths of a king starting and ending at the origin. -/
def a (n : ℕ) : ℕ :=
  Fintype.card {w : Fin n → KingStep //
    (∑ i, (w i).1.1 = 0) ∧ (∑ i, (w i).1.2 = 0)}

/-- 
Conjecture: The sequence $a(n)$ satisfies the congruence
$a(n p^k) \equiv a(n p^{k-1}) \pmod{p^{2k}}$
for any prime $p \geq 5$, $n > 0$, and $k > 0$.
-/
@[category research open, AMS 5 11]
theorem oeis_a094061_congruence (p n k : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) 
    (hn : 0 < n) (hk : 0 < k) :
    a (n * p ^ k) ≡ a (n * p ^ (k - 1)) [MOD p ^ (2 * k)] := by
  sorry

end OeisA094061
