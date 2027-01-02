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
# Conjecture 15.102

by V. E. Shpilrain

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 15.102.
-/

@[expose] public section

namespace Kourovka.«15.102»

/--
(W. Magnus). An element $r$ of a free group $F_{n}$ is called a normal root of an element
$u\in F_{n}$ if $u$ belongs to the normal closure of $r$ in $F_{n}$. Can an element $u$ that lies
outside the commutator subgroup $[F_{n},\,F_{n}]$ have infinitely many non-conjugate normal roots?
-/
@[category research open, question, AMS 20]
theorem kourovka_15_102 :
    ∃ (n : ℕ) (u : FreeGroup (Fin n)), u ∉ commutator (FreeGroup (Fin n)) ∧
      (ConjClasses.mk '' {r | u ∈ Subgroup.normalClosure {r}}).Infinite := by
  sorry

end Kourovka.«15.102»
