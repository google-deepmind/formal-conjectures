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
# Conjecture 12.63

by P. M. Neumann

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 12.63.
-/

@[expose] public section

namespace Kourovka.«12.63»

/--
Does there exist a soluble permutation group of infinite degree that has only finitely many orbits
on triples? Conjecture: No.

Comment of 2001: It is proved (D. Macpherson, in: Advances in algebra and model theory (Algebra
Logic Appl., 9), Gordon & Breach, Amsterdam, 1997, 87–92) that every infinite soluble permutation
group has infinitely many orbits on quadruples.

We state the conjectured answer. Triples are read as ordered triples `Fin 3 → Ω`.
-/
@[category research open, question, AMS 20]
theorem kourovka_12_63 :
    ∀ (Ω : Type), Infinite Ω → ∀ G : Subgroup (Equiv.Perm Ω), Group.IsSolvable G →
      Infinite (MulAction.orbitRel.Quotient G (Fin 3 → Ω)) := by
  sorry

end Kourovka.«12.63»
