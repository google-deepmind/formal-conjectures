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
# Problem 19.32

by A. Gaglione

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 19.32.
-/

@[expose] public section

namespace Kourovka.«19.32»

/-- The free group in the Burnside variety of exponent $p$ on the generators $a_1, \ldots, a_r$:
the quotient of the free group on $r$ generators by the normal closure of all $p$-th powers. -/
abbrev BurnsideFree (p r : ℕ) : Type :=
  PresentedGroup {v : FreeGroup (Fin r) | ∃ u : FreeGroup (Fin r), v = u ^ p}

/-- The image of the generator $a_i$ in the free Burnside group. -/
def gen (p r : ℕ) (i : Fin r) : BurnsideFree p r :=
  PresentedGroup.of i

/-- A one-variable word $w(a_1, \ldots, a_r, x)$: a word in the generators $a_1, \ldots, a_r$
and one extra letter $x$. -/
abbrev OneVariableWord (r : ℕ) : Type :=
  FreeGroup (Fin r ⊕ Unit)

/-- The value of the word $w(a_1, \ldots, a_r, x)$ in the free Burnside group when the letter
$x$ is replaced by the element $b$. -/
def evalAt (p r : ℕ) (w : OneVariableWord r) (b : BurnsideFree p r) : BurnsideFree p r :=
  FreeGroup.lift (Sum.elim (gen p r) fun _ => b) w

/--
Let $p \geqslant 673$ be a prime and $r \geqslant 2$ be an integer. Let $B$ be the free group in
the Burnside variety of exponent $p$ on $a_1, \ldots, a_r$. Must every non-identical one-variable
equation $w(a_1, \ldots, a_r, x) = 1$ over $B$ have at most finitely many solutions in $B$?

An equation is *non-identical* if it does not hold for every $x \in B$.
-/
@[category research open, question, AMS 20]
theorem kourovka_19_32 :
    ∀ p : ℕ, p.Prime → 673 ≤ p → ∀ r : ℕ, 2 ≤ r →
      ∀ w : OneVariableWord r, (∃ b : BurnsideFree p r, evalAt p r w b ≠ 1) →
        {b : BurnsideFree p r | evalAt p r w b = 1}.Finite := by
  sorry

end Kourovka.«19.32»
