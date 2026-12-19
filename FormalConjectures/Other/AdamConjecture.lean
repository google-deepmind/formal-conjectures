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
# Ádám's conjecture on arc reversals

*References:*
* [Open Problem Garden](http://www.openproblemgarden.org/op/adams_conjecture)
* [Ad64] Ádám, A. (1964). "Problem 2." In *Theory of Graphs and its Applications*
  (M. Fiedler, ed.), Proc. Symp. Smolenice 1963, Publishing House of the Czechoslovak Academy
  of Sciences, Prague.
* [Th87] Thomassen, C. (1987). "Counterexamples to Ádám's conjecture on arc reversals in
  directed graphs." *J. Combin. Theory Ser. B* 42, pp. 128--130.
* [BR79] Beineke, L. W. and Reid, K. B. (1979). "Tournaments." In *Selected Topics in Graph
  Theory*, Academic Press, pp. 169--204.
* [BG09] Bang-Jensen, J. and Gutin, G. (2009). *Digraphs: Theory, Algorithms and Applications*,
  2nd edition, Springer.
* [Th23] Thomassen, C. (2023). "Ádám's conjecture." *J. Combin. Theory Ser. B* 161,
  pp. 15--20. [doi:10.1016/j.jctb.2023.01.005](https://doi.org/10.1016/j.jctb.2023.01.005)

Ádám conjectured that every directed graph with at least one directed cycle has an arc whose
reversal decreases the number of directed cycles. The conjecture is false when parallel arcs are
allowed [Th87], and Thomassen [Th23] also disproved it for oriented graphs. The restriction to
tournaments [BR79], [BG09] remains open.
-/

@[expose] public section

namespace AdamConjecture

variable {V : Type*}

/-- A digraph is an **oriented graph** if it has no loops and no pair of opposite arcs. -/
def IsOriented (G : Digraph V) : Prop :=
  (∀ v, ¬ G.Adj v v) ∧ ∀ u v, G.Adj u v → ¬ G.Adj v u

/-- The digraph obtained from `G` by reversing the arc `u → v`: the arc `u → v` is removed, the
arc `v → u` is added, and every other arc is unchanged. -/
def reverseArc (G : Digraph V) (u v : V) : Digraph V where
  Adj x y := (G.Adj x y ∧ ¬ (x = u ∧ y = v)) ∨ (x = v ∧ y = u)

/-- The number of directed cycles of `G`.

A directed cycle $v_1 \to v_2 \to \dots \to v_k \to v_1$ through $k \ge 2$ distinct vertices
corresponds to exactly one cyclic permutation $\sigma$ of `V` with $\sigma(v_i) = v_{i+1}$ and
support $\{v_1, \dots, v_k\}$. So we count the cyclic permutations that send every moved vertex
along an arc of `G`. -/
noncomputable def numDirectedCycles (G : Digraph V) : ℕ :=
  {σ : Equiv.Perm V | σ.IsCycle ∧ ∀ v, σ v ≠ v → G.Adj v (σ v)}.ncard

/-- Reversing an arc of an oriented graph twice gives back the original graph. -/
@[category API, AMS 5]
theorem reverseArc_reverseArc (G : Digraph V) {u v : V} (huv : G.Adj u v)
    (hvu : ¬ G.Adj v u) : reverseArc (reverseArc G u v) v u = G := by
  have hne : u ≠ v := fun h => hvu (h ▸ huv)
  ext x y
  simp only [reverseArc]
  by_cases hx : x = u <;> by_cases hy : y = v <;> by_cases hx' : x = v <;> by_cases hy' : y = u <;>
    subst_vars <;> simp_all

/-- Reversing an arc of a tournament gives a tournament. -/
@[category API, AMS 5]
theorem isTournament_reverseArc (G : Digraph V) (hG : G.IsTournament) {u v : V}
    (huv : G.Adj u v) : (reverseArc G u v).IsTournament := by
  obtain ⟨hloop, hG⟩ := hG
  have hne : u ≠ v := fun h => hloop u (h ▸ huv)
  refine ⟨fun x => ?_, fun a b hab => ?_⟩
  · simp only [reverseArc]
    rintro (⟨hxx, -⟩ | ⟨rfl, h⟩)
    · exact hloop x hxx
    · exact hne h.symm
  · simp only [reverseArc]
    by_cases h1 : a = u ∧ b = v
    · obtain ⟨rfl, rfl⟩ := h1
      simp [hab, hab.symm]
    · by_cases h2 : a = v ∧ b = u
      · obtain ⟨rfl, rfl⟩ := h2
        simp [hab, hab.symm]
      · have h3 : ¬ (b = u ∧ a = v) := fun h => h2 ⟨h.2, h.1⟩
        have h4 : ¬ (b = v ∧ a = u) := fun h => h1 ⟨h.2, h.1⟩
        simp only [h1, h2, h3, h4, not_false_eq_true, and_true, or_false]
        exact hG a b hab

/-- The directed triangle $0 \to 1 \to 2 \to 0$. -/
def directedTriangle : Digraph (Fin 3) where
  Adj i j := j = i + 1

/-- The directed triangle has exactly one directed cycle. -/
@[category test, AMS 5]
theorem numDirectedCycles_directedTriangle : numDirectedCycles directedTriangle = 1 := by
  have key : ∀ σ : Equiv.Perm (Fin 3), (∃ x, σ x ≠ x) → (∀ v, σ v ≠ v → σ v = v + 1) →
      σ = finRotate 3 := by
    decide
  have h : {σ : Equiv.Perm (Fin 3) | σ.IsCycle ∧ ∀ v, σ v ≠ v → directedTriangle.Adj v (σ v)} =
      {finRotate 3} := by
    ext σ
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, directedTriangle]
    constructor
    · rintro ⟨⟨x, hx, -⟩, hσ⟩
      exact key σ ⟨x, hx⟩ hσ
    · rintro rfl
      exact ⟨isCycle_finRotate, fun v _ => finRotate_apply v⟩
  rw [numDirectedCycles, h, Set.ncard_singleton]

/-- Reversing the arc $0 \to 1$ of the directed triangle gives a transitive tournament, which
has no directed cycle. -/
@[category test, AMS 5]
theorem numDirectedCycles_reverseArc_directedTriangle :
    numDirectedCycles (reverseArc directedTriangle 0 1) = 0 := by
  have key : ∀ σ : Equiv.Perm (Fin 3), (∃ x, σ x ≠ x) →
      ¬ ∀ v, σ v ≠ v → (σ v = v + 1 ∧ ¬ (v = 0 ∧ σ v = 1)) ∨ (v = 1 ∧ σ v = 0) := by
    decide
  rw [numDirectedCycles, Set.ncard_eq_zero, Set.eq_empty_iff_forall_notMem]
  rintro σ ⟨⟨x, hx, -⟩, hσ⟩
  exact key σ ⟨x, hx⟩ hσ

/--
**Ádám's conjecture for oriented graphs — disproved.**

Ádám [Ad64] conjectured that every directed graph with at least one directed cycle has an arc
whose reversal decreases the number of directed cycles. Here the conjecture is stated for oriented
graphs, where reversing an arc gives an oriented graph again.

This is **false**: Thomassen [Th23, Theorem 1] constructed infinitely many strongly
$2$-connected oriented graphs in which no arc reversal decreases the number of directed cycles.
Earlier counterexamples [Th87] used parallel arcs, which `Digraph` cannot represent.
-/
@[category research solved, AMS 5]
theorem adam_conjecture : ¬
    ∀ {V : Type} [Fintype V] (G : Digraph V),
      IsOriented G → 0 < numDirectedCycles G →
        ∃ u v, G.Adj u v ∧ numDirectedCycles (reverseArc G u v) < numDirectedCycles G := by
  sorry

/--
**Ádám's conjecture for tournaments.**

Every tournament with at least one directed cycle, that is, every tournament that is not
transitive, has an arc whose reversal decreases the number of directed cycles.

*References:* [BR79], [BG09], [Th23].
-/
@[category research open, AMS 5]
theorem adam_conjecture.variants.tournament :
    ∀ {V : Type} [Fintype V] (G : Digraph V),
      G.IsTournament → 0 < numDirectedCycles G →
        ∃ u v, G.Adj u v ∧ numDirectedCycles (reverseArc G u v) < numDirectedCycles G := by
  sorry

end AdamConjecture
