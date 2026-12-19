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
# Conjecture 16.3

by Z. Arad

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 16.3.
-/

@[expose] public section

namespace Kourovka.«16.3»

/--
Is it true that if $G$ is a finite group with all conjugacy classes of distinct sizes, then
$G\cong{\mathbb{S}}_{3}$?

This is true if $G$ is solvable (J. Zhang, J. Algebra, 170 (1994), 608–624); it is also known that
$F(G)$ is nontrivial (Z. Arad, M. Muzychuk, A. Oliver, J. Algebra, 280 (2004), 537–576).

The trivial group has one conjugacy class, so $G$ is assumed non-trivial.
-/
@[category research open, question, AMS 20]
theorem kourovka_16_3 :
    ∀ (G : Type) (_ : Group G), Finite G → Nontrivial G →
      (∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) →
        Nonempty (G ≃* Equiv.Perm (Fin 3)) := by
  sorry

end Kourovka.«16.3»
