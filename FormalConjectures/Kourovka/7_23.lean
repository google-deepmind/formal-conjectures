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
# Problem 7.23

by A. V. Kuznetsov

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 7.23.
-/

@[expose] public section

namespace Kourovka.«7.23»

/-- A coded group word in countably many variables. A letter $(i, \mathrm{true})$ denotes the
variable $x_i$, and $(i, \mathrm{false})$ denotes $x_i^{-1}$. -/
abbrev Word := List (ℕ × Bool)

/-- The variety defined by the identities $w = 1$ for words $w$ in the list $L$ is abelian:
every group satisfying all of these identities is abelian. -/
def DefinesAbelianVariety (L : List Word) : Prop :=
  ∀ (G : Type) [Group G],
    (∀ w ∈ L, ∀ f : FreeGroup ℕ →* G, f (FreeGroup.mk w) = 1) →
      ∀ x y : G, x * y = y * x

/--
Does there exist an algorithm which decides, for a given list of group identities, whether the
elementary theory of the variety given by this list is soluble, that is, by
(A. P. Zamyatin, Algebra and Logic, 17, no. 1 (1978), 13–17), whether this variety is abelian?

The input is a finite list. Following the source, the question is stated using Zamyatin's
equivalent criterion that the variety is abelian.
-/
@[category research open, question, AMS 3 20 68]
theorem kourovka_7_23 :
    ComputablePred (fun L : List Word => DefinesAbelianVariety L) := by
  sorry

/-- The empty list of identities does not define an abelian variety. -/
@[category test, AMS 20]
theorem not_definesAbelianVariety_nil : ¬ DefinesAbelianVariety [] := by
  intro h
  have := h (Equiv.Perm (Fin 3)) (by simp) (Equiv.swap 0 1) (Equiv.swap 1 2)
  have h0 := congrArg (fun σ : Equiv.Perm (Fin 3) => σ 0) this
  revert h0
  decide

end Kourovka.«7.23»
