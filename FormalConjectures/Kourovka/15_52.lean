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
# Problem 15.52

by V. D. Mazurov

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 15.52.
-/

@[expose] public section

namespace Kourovka.«15.52»

/-- A group bundled with its group structure, used to iterate the automorphism group. -/
structure Grp where
  /-- The underlying type. -/
  carrier : Type
  /-- The group structure. -/
  [group : Group carrier]

attribute [instance] Grp.group

/-- The automorphism group of a bundled group, again as a bundled group. -/
def Grp.aut (G : Grp) : Grp := ⟨MulAut G.carrier⟩

/-- The `i`-th term $G_i$ of the automorphism tower $G_0 = G$, $G_{i+1} = \operatorname{Aut} G_i$. -/
def Grp.autTower (G : Grp) : ℕ → Grp
  | 0 => G
  | i + 1 => (G.autTower i).aut

/--
(Well-known problem). By a famous theorem of Wielandt the sequence $G_0 = G, G_1, \dots$, where
$G_{i+1} = \operatorname{Aut} G_i$, stabilizes for any finite group $G$ with trivial centre.
Does there exist a function $f$ of natural argument such that $|G_i| \leqslant f(|G|)$ for all
$i = 0, 1, \dots$ for an arbitrary finite group $G$ and the same kind of sequence?
-/
@[category research open, question, AMS 20]
theorem kourovka_15_52 :
    ∃ f : ℕ → ℕ, ∀ (G : Grp), Finite G.carrier →
      ∀ i : ℕ, Nat.card (G.autTower i).carrier ≤ f (Nat.card G.carrier) := by
  sorry

end Kourovka.«15.52»
