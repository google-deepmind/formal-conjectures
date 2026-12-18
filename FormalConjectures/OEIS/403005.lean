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
# Coordination sequence of the hexagonal layers of the 4H diamond-type network

Close-packed bilayers are stacked $ABAC$ repeated. Each atom is bonded to the atom straight
above or below it in its bilayer and to the three nearest atoms of the neighbouring bilayer.
The sequence counts the atoms at graph distance $n$ from an atom of a hexagonal ($B$ or $C$)
bilayer.

A site $(h, X, Y)$ lies in bilayer $\lfloor h/2 \rfloor$ (lower side if $h$ is even, upper side
if $h$ is odd); its in-plane position is $(X a_1 + Y a_2)/3$ for a triangular lattice basis
$a_1, a_2$, and the letters $A, B, C$ are $0, 1, 2$.

*References:*
- [A403005](https://oeis.org/A403005)
- Ryu Keonwoo, [Lean 4 proof of the recurrence](https://github.com/aircloud09/a403005/blob/945b2567f5dd7773ed9737b29ba5ab1ecd7869a2/lean/A403005/FormalConjectures.lean)
  (theorem `OeisA403005.recurrence`, from the general shell formula `Diamond.coordination`).
-/

@[expose] public section

namespace OeisA403005

/-- The letter of bilayer `k` in the stacking $ABAC$ repeated. -/
def letter (k : ℤ) : ℤ := if k % 4 = 1 then 1 else if k % 4 = 3 then 2 else 0

/-- The sign `±1` of the bonds from bilayer `k` up to bilayer `k + 1`. -/
def eps (k : ℤ) : ℤ := if (letter (k + 1) - letter k) % 3 = 1 then 1 else -1

/-- The bond between planes `h` and `g = h ± 1` moves the in-plane point by
`d • (1,1)`, `d • (-2,1)` or `d • (1,-2)`, with `d = 0` inside a bilayer. -/
def slip (h g : ℤ) : ℤ :=
  if g = h + 1 then (if h % 2 = 0 then 0 else eps (h / 2))
  else -(if g % 2 = 0 then 0 else eps (g / 2))

/-- The bonds of the network. -/
def bond (p q : ℤ × ℤ × ℤ) : Prop :=
  (q.1 = p.1 + 1 ∨ q.1 = p.1 - 1) ∧
  let d := slip p.1 q.1
  (q.2.1 = p.2.1 + d ∧ q.2.2 = p.2.2 + d) ∨
  (q.2.1 = p.2.1 - 2 * d ∧ q.2.2 = p.2.2 + d) ∨
  (q.2.1 = p.2.1 + d ∧ q.2.2 = p.2.2 - 2 * d)

/-- Walks with exactly `n` bonds from `root` to `p`. -/
def walk (root : ℤ × ℤ × ℤ) : ℕ → ℤ × ℤ × ℤ → Prop
  | 0, p => p = root
  | n + 1, p => ∃ q, walk root n q ∧ bond q p

/-- `p` is at graph distance exactly `n` from `root`. -/
def distanceIs (root : ℤ × ℤ × ℤ) (n : ℕ) (p : ℤ × ℤ × ℤ) : Prop :=
  walk root n p ∧ ∀ m < n, ¬ walk root m p

/-- The lower atom of bilayer `1` (a $B$ bilayer), as in the OEIS program. -/
def root : ℤ × ℤ × ℤ := (2, 1, 1)

/-- $a(n)$, the number of atoms at distance $n$ from `root` (`0` if that set were infinite). -/
noncomputable def a (n : ℕ) : ℤ := Nat.card {p // distanceIs root n p}

/--
The recurrence $a(n) = 2a(n-1) - a(n-2) + a(n-8) - 2a(n-9) + a(n-10)$ holds for $n \ge 11$.
-/
@[category research solved, AMS 5]
theorem recurrence (n : ℕ) (hn : 11 ≤ n) :
    a n = 2 * a (n - 1) - a (n - 2) + a (n - 8) - 2 * a (n - 9) + a (n - 10) := by
  sorry

end OeisA403005
