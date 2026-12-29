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
# Gaifman's Conjecture

*References:*
* Haim Gaifman, *Operations on relational structures, functors and classes. I*,
  Proceedings of the Tarski Symposium (Proc. Sympos. Pure Math., Vol. XXV),
  American Mathematical Society, 1974, pp. 21–39.
* Anand Pillay and Saharon Shelah, *Classification theory over a predicate, I*,
  Notre Dame J. Formal Logic 26(4), 1985, pp. 361–376.
* [Saharon Shelah and Alexander Usvyatsov, *Stable amalgamation over a predicate and the Gaifman
  property*](https://arxiv.org/abs/2507.12631), 2025 (Introduction and Section 2.1).
-/

@[expose] public section

namespace GaifmanConjecture

open scoped FirstOrder
open FirstOrder.Language

universe u v w

/-- The $P$-part $M^P$ of an $L$-structure $M$: the $L$-substructure on $\{x \in M \mid P(x)\}$. -/
def pPart {L : FirstOrder.Language.{u, v}} [L.IsRelational] (P : L.Relations 1)
    (M : Type w) [L.Structure M] : L.Substructure M where
  carrier := {x | Structure.RelMap P ![x]}
  fun_mem f := isEmptyElim f

/-- The theory $T^P$ of the $P$-part of models of $T$. -/
def theoryOfP {L : FirstOrder.Language.{u, v}} [L.IsRelational] (P : L.Relations 1)
    (T : L.Theory) : L.Theory :=
  ⋂ M : Theory.ModelType.{u, v, max u v} T, L.completeTheory (pPart P M)

/-- **Gaifman's Conjecture (1974):** Let $L$ be a countable relational first-order language with a
unary predicate $P$, and $T$ a complete $L$-theory implying $\exists x, P(x)$. If $T$ is relatively
categorical over $P$ (for all $M, N \models T$, every $L$-isomorphism $M^P \cong N^P$ extends to an
$L$-isomorphism $M \cong N$), then $T$ has the Gaifman property over $P$: every model of $T^P$ is
$L$-isomorphic to $M^P$ for some $M \models T$. -/
@[category research open, AMS 3]
theorem gaifman_conjecture {L : FirstOrder.Language.{u, v}} [L.IsRelational]
    (hL : Countable L.Symbols) (P : L.Relations 1) {T : L.Theory} (hT : T.IsComplete)
    (hP : ∀ M : Theory.ModelType.{u, v, max u v} T, Nonempty (pPart P M))
    (hcat : ∀ (M N : Theory.ModelType.{u, v, w} T) (f : pPart P M ≃[L] pPart P N),
      ∃ g : M ≃[L] N, ∀ x : pPart P M, g x = f x) :
    ∀ B : Theory.ModelType.{u, v, w} (theoryOfP P T),
      ∃ M : Theory.ModelType.{u, v, w} T, Nonempty (pPart P M ≃[L] B) := by
  sorry

end GaifmanConjecture
