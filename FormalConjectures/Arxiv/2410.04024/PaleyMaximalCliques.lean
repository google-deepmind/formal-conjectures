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
# Second largest maximal cliques in small Paley graphs of square order

The Paley graph $P(q^2)$ of square order has the elements of the field with $q^2$ elements as
vertices, two of them adjacent when their difference is a nonzero square. The subfield of order $q$
is a maximum clique. For $q \equiv \varepsilon \pmod{4}$ with $\varepsilon \in \{1, 3\}$, Baker et
al. (1996) construct maximal cliques of size $(q + \varepsilon) / 2$ and conjecture that no maximal
clique has a size strictly between $(q + \varepsilon) / 2$ and $q$. Chen, Goryainov and Hu describe
the exceptional second largest maximal cliques that occur for $q \in \{9, 11, 13, 17, 19, 23\}$.

*Reference:* [arxiv/2410.04024](https://arxiv.org/abs/2410.04024)
**Second largest maximal cliques in small Paley graphs of square order**
by *Huye Chen, Sergey Goryainov, Cong Hu*
-/

@[expose] public section

namespace Arxiv.«2410.04024»

/-- A set of elements of a field in which every two distinct elements differ by a square, that is a
clique in the Paley graph of the field. -/
def IsPaleyClique {F : Type*} [Field F] (S : Set F) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → IsSquare (x - y)

/-- Conjecture of Baker et al.: if $F$ has $q^2$ elements for an odd prime power $q$, then no
maximal clique of the Paley graph of $F$ has a size strictly between $(q + \varepsilon) / 2$ and
$q$, where $\varepsilon = q \bmod 4$. -/
@[category research open, AMS 5 11]
theorem no_maximal_clique_between {F : Type*} [Field F] [Fintype F] (q : ℕ) (hq : IsPrimePow q)
    (hodd : Odd q) (hcard : Fintype.card F = q ^ 2) (S : Finset F)
    (hS : IsPaleyClique (S : Set F))
    (hmax : ∀ T : Finset F, IsPaleyClique (T : Set F) → S ⊆ T → T = S) :
    ¬ ((q + q % 4) / 2 < S.card ∧ S.card < q) := by
  sorry

end Arxiv.«2410.04024»
