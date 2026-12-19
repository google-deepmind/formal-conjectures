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
# The Bermond–Thomassen conjecture

Bermond and Thomassen [BeTh81] conjectured that every digraph with minimum out-degree at least
$2k - 1$ contains $k$ vertex-disjoint directed cycles. The case $k = 1$ is easy, the case $k = 2$
was proved by Thomassen [Th83] and the case $k = 3$ by Lichiardopol, Pór and Sereni [LPS09]. The
conjecture holds for tournaments [BBT14], and Alon [Al96] proved that minimum out-degree $64k$
suffices. It is open for every $k \ge 4$.

*References:*
* [Open Problem Garden](https://www.openproblemgarden.org/op/the_bermond_thomassen_conjecture)
* [BeTh81] Bermond, J.-C. and Thomassen, C. (1981). "Cycles in digraphs — a survey."
  *J. Graph Theory* 5, pp. 1--43.
* [Th83] Thomassen, C. (1983). "Disjoint cycles in digraphs." *Combinatorica* 3,
  pp. 393--396.
* [Al96] Alon, N. (1996). "Disjoint directed cycles." *J. Combin. Theory Ser. B* 68,
  pp. 167--178.
* [LPS09] Lichiardopol, N., Pór, A. and Sereni, J.-S. (2009). "A step toward the
  Bermond–Thomassen conjecture about disjoint cycles in digraphs." *SIAM J. Discrete Math.* 23,
  pp. 979--992.
* [BBT14] Bang-Jensen, J., Bessy, S. and Thomassé, S. (2014). "Disjoint 3-cycles in tournaments:
  a proof of the Bermond–Thomassen conjecture for tournaments." *J. Graph Theory* 75,
  pp. 284--302.
* [BWW26] Bang-Jensen, J., Wang, G. and Wang, Y. (2026). "An asymptotic bound for the
  Bermond–Thomassen conjecture." arXiv preprint
  [arXiv:2610.11517](https://arxiv.org/abs/2610.11517).
-/

@[expose] public section

namespace BermondThomassenConjecture

open Digraph

/-- `G` contains `k` pairwise vertex-disjoint directed cycles. -/
def HasDisjointCycles {V : Type*} (G : Digraph V) (k : ℕ) : Prop :=
  ∃ σ : Fin k → Equiv.Perm V, (∀ i, G.IsDirectedCycle (σ i)) ∧
    Pairwise fun i j => (σ i).Disjoint (σ j)

/--
**The Bermond–Thomassen conjecture** [BeTh81].

For every positive integer $k$, every finite digraph with minimum out-degree at least $2k - 1$
contains $k$ vertex-disjoint directed cycles.

Conventions:
* Digraphs are loopless: a loop is not a directed cycle, but it would count towards the
  out-degree. Pairs of opposite arcs are allowed, and a $2$-cycle $u \to v \to u$ is a directed
  cycle.
* The vertex type is nonempty, since otherwise the degree condition holds vacuously.
* The bound $2k - 1$ is sharp: the complete symmetric digraph on $2k - 1$ vertices has minimum
  out-degree $2k - 2$, and it has no $k$ disjoint cycles by `not_hasDisjointCycles_of_card_lt`.
-/
@[category research open, AMS 5]
theorem bermond_thomassen_conjecture :
    ∀ (k : ℕ), 0 < k → ∀ {V : Type} [Fintype V] [Nonempty V] (G : Digraph V),
      (∀ v, ¬ G.Adj v v) → (∀ v, 2 * k - 1 ≤ {w | G.Adj v w}.ncard) →
      HasDisjointCycles G k := by
  sorry

/--
**The case $k = 2$** [Th83]: every finite digraph with minimum out-degree at least $3$ contains
two vertex-disjoint directed cycles.
-/
@[category research solved, AMS 5]
theorem bermond_thomassen_conjecture.variants.two :
    ∀ {V : Type} [Fintype V] [Nonempty V] (G : Digraph V),
      (∀ v, ¬ G.Adj v v) → (∀ v, 3 ≤ {w | G.Adj v w}.ncard) →
      HasDisjointCycles G 2 := by
  sorry

/--
**The case $k = 3$** [LPS09]: every finite digraph with minimum out-degree at least $5$ contains
three vertex-disjoint directed cycles.
-/
@[category research solved, AMS 5]
theorem bermond_thomassen_conjecture.variants.three :
    ∀ {V : Type} [Fintype V] [Nonempty V] (G : Digraph V),
      (∀ v, ¬ G.Adj v v) → (∀ v, 5 ≤ {w | G.Adj v w}.ncard) →
      HasDisjointCycles G 3 := by
  sorry

/--
**Tournaments** [BBT14]: every finite tournament with minimum out-degree at least $2k - 1$
contains $k$ vertex-disjoint directed cycles (in fact $k$ disjoint directed triangles).
-/
@[category research solved, AMS 5]
theorem bermond_thomassen_conjecture.variants.tournament :
    ∀ (k : ℕ), 0 < k → ∀ {V : Type} [Fintype V] [Nonempty V] (G : Digraph V),
      G.IsTournament → (∀ v, 2 * k - 1 ≤ {w | G.Adj v w}.ncard) →
      HasDisjointCycles G k := by
  sorry

/--
**Alon's linear bound** [Al96]: every finite digraph with minimum out-degree at least $64k$
contains $k$ vertex-disjoint directed cycles.
-/
@[category research solved, AMS 5]
theorem bermond_thomassen_conjecture.variants.alon :
    ∀ (k : ℕ) {V : Type} [Fintype V] [Nonempty V] (G : Digraph V),
      (∀ v, ¬ G.Adj v v) → (∀ v, 64 * k ≤ {w | G.Adj v w}.ncard) →
      HasDisjointCycles G k := by
  sorry

/--
**Asymptotic version** [BWW26]: for every $\varepsilon > 0$ and every sufficiently large $k$,
every finite digraph with minimum out-degree at least $(2 + \varepsilon)k$ contains $k$
vertex-disjoint directed cycles. [BWW26] (an arXiv preprint) prove the stronger statement that
minimum out-degree $2k + O(k^{3/4}\sqrt{\log k})$ suffices for all large $k$.
-/
@[category research solved, AMS 5]
theorem bermond_thomassen_conjecture.variants.asymptotic :
    ∀ ε > (0 : ℝ), ∀ᶠ k : ℕ in Filter.atTop, ∀ {V : Type} [Fintype V] [Nonempty V]
      (G : Digraph V), (∀ v, ¬ G.Adj v v) →
      (∀ v, (2 + ε) * (k : ℝ) ≤ ({w | G.Adj v w}.ncard : ℝ)) →
      HasDisjointCycles G k := by
  sorry

/-- A digraph with fewer than $2k$ vertices has no $k$ vertex-disjoint directed cycles, since
every directed cycle has at least two vertices. -/
@[category API, AMS 5]
theorem not_hasDisjointCycles_of_card_lt {V : Type*} [Fintype V] (G : Digraph V) {k : ℕ}
    (h : Fintype.card V < 2 * k) : ¬ HasDisjointCycles G k := by
  classical
  rintro ⟨σ, hσ, hdisj⟩
  exact absurd (two_mul_le_card_of_isDirectedCycle hσ hdisj) (not_le.mpr h)

/-- The directed triangle $0 \to 1 \to 2 \to 0$. -/
def directedTriangle : Digraph (Fin 3) where
  Adj i j := j = i + 1

/-- The directed triangle contains a directed cycle. -/
@[category test, AMS 5]
theorem hasDisjointCycles_directedTriangle_one : HasDisjointCycles directedTriangle 1 :=
  ⟨fun _ => finRotate 3, fun _ => ⟨isCycle_finRotate, fun v _ => finRotate_apply v⟩,
    fun i j hij => absurd (Subsingleton.elim i j) hij⟩

end BermondThomassenConjecture
