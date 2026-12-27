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
# Mathoverflow 519988: A Wythoff-like game on products of powers of two and three

Consider positions $(a,b) \in \mathbb{N}^2$ with $a + b \equiv 0 \pmod 3$. For $k \ge 1$, a
move subtracts $(3k,0)$, $(0,3k)$, $(2k,k)$ or $(k,2k)$, keeping both coordinates nonnegative.
A position is a P-position if no move leads to another P-position. The source proves that
$f(a,b) = (a - 2b)/3$ is injective on P-positions and attains every nonnegative integer.

*References:*
- [mathoverflow/519988](https://mathoverflow.net/questions/519988).
- Asked by [*No Name*](https://mathoverflow.net/users/28489927/no-name).
-/

@[expose] public section

namespace Mathoverflow519988

/-- Whether $(a,b)$ is a P-position, computed from the table of levels with smaller sums
$a+b$. The table entry for level $t$ is indexed by the first coordinate. -/
def nextLevel (prev : List (ℕ → Bool)) : ℕ → Bool :=
  let t := prev.length
  let get (x y : ℕ) : Bool := (prev.getD (x + y) (fun _ => false)) x
  fun a =>
    let b := t - a
    decide (t % 3 = 0) &&
      (List.range t).all fun j =>
        let k := j + 1
        !(decide (3 * k ≤ a) && get (a - 3 * k) b) &&
        !(decide (3 * k ≤ b) && get a (b - 3 * k)) &&
        !(decide (2 * k ≤ a ∧ k ≤ b) && get (a - 2 * k) (b - k)) &&
        !(decide (k ≤ a ∧ 2 * k ≤ b) && get (a - k) (b - 2 * k))

/-- The tables of P-positions for all levels $0, \ldots, t$. At level $0$, the only position is
$(0,0)$, which is a P-position. -/
def levels : ℕ → List (ℕ → Bool)
  | 0 => [fun a => decide (a = 0)]
  | t + 1 =>
    let prev := levels t
    prev ++ [nextLevel prev]

/-- The P-positions of the game. -/
def IsP (a b : ℕ) : Prop := ((levels (a + b)).getD (a + b) (fun _ => false)) a = true

/-- Does $(a,b) \mapsto (a - 2b)/3$ attain every negative integer on the P-positions? -/
@[category research open, question, AMS 5 91]
theorem mathoverflow_519988 :
    ∀ m : ℕ, 0 < m → ∃ a b : ℕ, IsP a b ∧ (2 : ℤ) * b - a = 3 * m := by
  sorry

@[category test, AMS 5]
theorem initial_positions :
    IsP 0 0 ∧ ¬ IsP 3 0 ∧ ¬ IsP 0 3 ∧ IsP 1 5 ∧ IsP 3 3 ∧ ¬ IsP 6 0 := by
  unfold IsP
  decide +kernel

end Mathoverflow519988
