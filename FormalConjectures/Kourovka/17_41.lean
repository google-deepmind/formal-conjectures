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
# Conjecture 17.41

by E. P. Vdovin

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v51), Problem 17.41.

- [Bur21] T. C. Burness, *Base sizes for primitive groups with soluble stabilisers*,
  Algebra Number Theory, 15, no. 7 (2021), 1755–1807.

See also Problem 21.4 of the notebook, which asks the same question for five possibly different
solvable subgroups $H_1, \ldots, H_5$.
-/

@[expose] public section

namespace Kourovka.«17.41»

/--
Let $S$ be a solvable subgroup of a finite group $G$ that has no nontrivial solvable normal
subgroups. (a) (L. Babai, A. J. Goodman, L. Pyber). Do there always exist seven conjugates of $S$
whose intersection is trivial?

The conjugates need not be distinct, so "seven conjugates" means at most seven conjugates.
A positive answer to part (b) gives a positive answer to this part.
-/
@[category research open, question, AMS 20]
theorem kourovka_17_41a :
    ∀ (G : Type) (_ : Group G), Finite G →
      (∀ N : Subgroup G, N.Normal → Group.IsSolvable N → N = ⊥) →
      ∀ S : Subgroup G, Group.IsSolvable S →
        ∃ x : Fin 7 → G, (⨅ i, S.map (MulAut.conj (x i)).toMonoidHom) = ⊥ := by
  sorry

/--
Let $S$ be a solvable subgroup of a finite group $G$ that has no nontrivial solvable normal
subgroups. (b) Do there always exist five conjugates of $S$ whose intersection is trivial?

The conjugates need not be distinct, so "five conjugates" means at most five conjugates.
-/
@[category research open, question, AMS 20]
theorem kourovka_17_41b :
    ∀ (G : Type) (_ : Group G), Finite G →
      (∀ N : Subgroup G, N.Normal → Group.IsSolvable N → N = ⊥) →
      ∀ S : Subgroup G, Group.IsSolvable S →
        ∃ x : Fin 5 → G, (⨅ i, S.map (MulAut.conj (x i)).toMonoidHom) = ⊥ := by
  sorry

/--
Part (b) has a positive answer if $S$ is a maximal subgroup of $G$ [Bur21].
-/
@[category research solved, AMS 20]
theorem kourovka_17_41.variants.maximal :
    ∀ (G : Type) (_ : Group G), Finite G →
      (∀ N : Subgroup G, N.Normal → Group.IsSolvable N → N = ⊥) →
      ∀ S : Subgroup G, IsCoatom S → Group.IsSolvable S →
        ∃ x : Fin 5 → G, (⨅ i, S.map (MulAut.conj (x i)).toMonoidHom) = ⊥ := by
  sorry

end Kourovka.«17.41»
