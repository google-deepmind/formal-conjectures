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
# Conjecture 12.58(a)

by A. A. Makhnëv

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 12.58(a).
-/

@[expose] public section

namespace Kourovka.«12.58a»

/-- A generalized quadrangle $GQ(s,t)$: an incidence system of points and lines in which every line
consists of $s+1$ points, every two different lines have at most one common point, each point
belongs to $t+1$ lines, and for any point $a$ not lying on a line $L$ there is a unique line
containing $a$ and intersecting $L$. There is at least one point, so that the empty system is
excluded. -/
structure IsGeneralizedQuadrangle {P L : Type*} (inc : P → L → Prop) (s t : ℕ) : Prop where
  nonempty : Nonempty P
  card_points (l : L) : Nat.card {p // inc p l} = s + 1
  card_lines (p : P) : Nat.card {l // inc p l} = t + 1
  eq_of_inc {l m : L} {p q : P} :
    l ≠ m → inc p l → inc p m → inc q l → inc q m → p = q
  existsUnique_line {a : P} {l : L} : ¬ inc a l → ∃! m, inc a m ∧ ∃ q, inc q m ∧ inc q l

/--
A generalized quadrangle $GQ(s,t)$ with parameters $s,t$ is by definition an incidence system
consisting of points and lines in which every line consists of $s+1$ points, every two different
lines have at most one common point, each point belongs to $t+1$ lines, and for any point $a$ not
lying on a line $L$ there is a unique line containing $a$ and intersecting $L$. Does $GQ(4,11)$
exist?
-/
@[category research open, question, AMS 5 20 51]
theorem kourovka_12_58a :
    ∃ (P L : Type) (inc : P → L → Prop), IsGeneralizedQuadrangle inc 4 11 := by
  sorry

end Kourovka.«12.58a»
