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
# Link-irregular tournaments

The directed link of a vertex `v` in a digraph `D` is the subdigraph induced by the vertices
joined to `v` by an arc in either direction. A digraph is link-irregular if no two distinct
vertices have isomorphic directed links. In a tournament every other vertex is joined to `v`, so
the link of `v` is the tournament with `v` deleted. The paper shows that link-irregular digraphs
on `n` vertices exist exactly for `n ≥ 5`, and conjectures that link-irregular tournaments exist
exactly for `n ≥ 6`. It gives explicit examples for `n ≤ 8` and checks the conjecture by computer
for `n ≤ 100`.

*Reference:* [arxiv/2512.20494](https://arxiv.org/abs/2512.20494)
**On Link-irregular Digraphs**
by *Alexander Bastien and Omid Khormali*
-/

@[expose] public section

namespace Arxiv.«2512.20494»

/-- `A` is the arc relation of a tournament on `Fin n`: there are no loops, and for distinct
vertices `u` and `v` exactly one of the arcs `u → v` and `v → u` is present. -/
def IsTournament {n : ℕ} (A : Fin n → Fin n → Prop) : Prop :=
  (∀ v, ¬ A v v) ∧ ∀ u v, u ≠ v → (A u v ↔ ¬ A v u)

/-- The tournament `A` is link-irregular: no two distinct vertices `u` and `v` have isomorphic
links. The link of `u` is the subdigraph on all vertices other than `u`, and an isomorphism of
links is a bijection between the two vertex sets that preserves and reflects arcs. -/
def IsLinkIrregular {n : ℕ} (A : Fin n → Fin n → Prop) : Prop :=
  ∀ u v, u ≠ v → ¬ ∃ e : {w // w ≠ u} ≃ {w // w ≠ v},
    ∀ a b : {w // w ≠ u}, A a.1 b.1 ↔ A (e a).1 (e b).1

/-- **Link-irregular tournaments.** For `n ≥ 2`, a link-irregular tournament on `n` vertices exists
if and only if `n ≥ 6`. The paper gives explicit examples for `n = 6, 7, 8` and checks the claim
by computer up to `n = 100`. The cases `n < 2` are excluded because they hold vacuously. -/
@[category research open, AMS 5]
theorem link_irregular_tournament_exists_iff (n : ℕ) (hn : 2 ≤ n) :
    (∃ A : Fin n → Fin n → Prop, IsTournament A ∧ IsLinkIrregular A) ↔ 6 ≤ n := by
  sorry

end Arxiv.«2512.20494»
