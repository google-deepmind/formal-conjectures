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
# Conjecture 20.15
by G.M.Bergman
*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v50)
-/

@[expose] public section
namespace Kourovka.«20.15»
-- define the residually finite group G

/--
Let $\kappa$ be an infinite cardinal. If residually finite group $G$ is embeddable in the full permutation group of a set of cardinality $\kappa$, must it be embeddable in the direct product of $\kappa$ finite groups?

The converse is true: any such direct product is residually finite and embeddable in the indicated permutation group. Also, the statement asked for becomes true if one replaces "direct product of $2^\kappa$ finite groups", since $G$ has cardinality at most $2^\kappa$, hence homomorphisms to that many finite groups can be chosen which, together, separate each element of $G$ from $e$.

See (G.M. Bergman, Indag. Math., 18 (2007), 349-403)

The answer is no: a countably infinite set already gives a counterexample. See the linked Lean 4
formal proof.
-/
@[category research solved, question, AMS 20,
  formal_proof using lean4 at
    "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-24-000184"]
theorem kourovka_20_15 :
    ¬ (∀ (G : Type*) (s : Type*), [Group G] → Infinite s → Group.ResiduallyFinite G
    → (∃ f : G →* Equiv.Perm s, Function.Injective f) →
    ∃ H : s → FiniteGrp, ∃ ψ : G →* Π ι, H ι, Function.Injective ψ) := by sorry


end Kourovka.«20.15»
