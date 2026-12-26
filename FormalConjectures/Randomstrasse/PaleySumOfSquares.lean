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
# Degree-four sum-of-squares bound for Paley cliques

Problem 28 of Randomstrasse 101 asks whether the degree-four sum-of-squares relaxation
improves polynomially on the square-root bound for the clique number of Paley graphs.

*References:*
- [Randomstrasse 101, Problems 25–29](https://randomstrasse101.math.ethz.ch/posts/PaleyGraph/).
-/

@[expose] public section

noncomputable section

namespace PaleySumOfSquares

/-- The Paley graph modulo $p$: distinct residues are adjacent when their difference is a
nonzero square. -/
def paleyGraph (p : ℕ) : SimpleGraph (ZMod p) :=
  SimpleGraph.fromRel fun i j => i ≠ j ∧ IsSquare (i - j)

/-- A degree-four pseudoexpectation for cliques of $G$, written in terms of its multilinear
moments. The value $m(S)$ represents the pseudoexpectation of $\prod_{v \in S} x_v$. -/
structure IsCliquePseudoexpectation {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (m : Finset V → ℝ) : Prop where
  normalized : m ∅ = 1
  nonclique : ∀ S : Finset V, S.card ≤ 4 → ¬ G.IsClique (S : Set V) → m S = 0
  positive : ∀ f : Finset V → ℝ,
    0 ≤ ∑ A ∈ (Finset.univ : Finset V).powerset.filter (fun A => A.card ≤ 2),
      ∑ B ∈ (Finset.univ : Finset V).powerset.filter (fun B => B.card ≤ 2),
        f A * f B * m (A ∪ B)

/-- The degree-four sum-of-squares upper bound on the clique number of $G$. -/
def sosCliqueBound {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) : ℝ :=
  sSup {y : ℝ | ∃ m : Finset V → ℝ,
    IsCliquePseudoexpectation G m ∧ y = ∑ v : V, m {v}}

/--
**Randomstrasse 101, Conjecture 28.** There exists $\varepsilon > 0$ such that the degree-four
sum-of-squares relaxation for the clique number of the Paley graph on $p$ vertices gives a
bound of $O(p^{1/2-\varepsilon})$, for primes $p \equiv 1 \pmod 4$.
-/
@[category research open, AMS 5 11 90]
theorem paley_degree_four_sos :
    ∃ ε : ℝ, 0 < ε ∧ ∃ C : ℝ, ∀ (p : ℕ) [NeZero p], p.Prime → p % 4 = 1 →
      sosCliqueBound (paleyGraph p) ≤ C * (p : ℝ) ^ (1 / 2 - ε) := by
  sorry

end PaleySumOfSquares
