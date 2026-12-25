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
# Jones' conjecture on cycle packings and feedback vertex sets in planar graphs

*References:*
* [Open Problem Garden, Jones' conjecture](http://www.openproblemgarden.org/op/jones_conjecture)
* [KLL02] T. Kloks, C. M. Lee and J. Liu, *New algorithms for $k$-face cover, $k$-feedback vertex
  set, and $k$-disjoint cycles on plane and planar graphs*, WG 2002, LNCS 2573, pp. 282--295.
* [BDMNPP19] M. Bonamy, F. Dross, T. Masařík, W. Nadara, M. Pilipczuk and M. Pilipczuk,
  *Jones' conjecture in subcubic graphs*, [arXiv:1912.01570](https://arxiv.org/abs/1912.01570).
* [BG26] P. Bärnkopf and E. Győri, *Jones' conjecture for Halin graphs and a bit more*,
  [arXiv:2401.07376](https://arxiv.org/abs/2401.07376).
-/

@[expose] public section

open SimpleGraph

namespace JonesConjecture

variable {V W : Type*}

/-- A **subdivision model** of `H` in `G`: an injective map of the vertices of `H`
to branch vertices of `G`, together with a path for each edge of `H` whose
internal vertices avoid the branch vertices and the internal vertices of every
other such path. -/
structure IsSubdivisionModel (H : SimpleGraph W) (G : SimpleGraph V) (f : W → V)
    (P : ∀ w w', H.Adj w w' → G.Walk (f w) (f w')) : Prop where
  injective : Function.Injective f
  isPath : ∀ w w' h, (P w w' h).IsPath
  internal_avoid : ∀ w w' h x, x ∈ (P w w' h).support.tail.dropLast → x ∉ Set.range f
  internal_disjoint : ∀ w₁ w₁' h₁ w₂ w₂' h₂, s(w₁, w₁') ≠ s(w₂, w₂') →
    ∀ x, x ∈ (P w₁ w₁' h₁).support.tail.dropLast → x ∉ (P w₂ w₂' h₂).support.tail.dropLast

/-- `G` contains a **subdivision** of `H`. -/
def ContainsSubdivision (H : SimpleGraph W) (G : SimpleGraph V) : Prop :=
  ∃ (f : W → V) (P : ∀ w w', H.Adj w w' → G.Walk (f w) (f w')), IsSubdivisionModel H G f P

/-- A finite simple graph is **planar** when it contains neither a subdivision of
$K_5$ nor a subdivision of $K_{3,3}$. This is Kuratowski's theorem. -/
def IsPlanar (G : SimpleGraph V) : Prop :=
  ¬ ContainsSubdivision (⊤ : SimpleGraph (Fin 5)) G ∧
    ¬ ContainsSubdivision (completeBipartiteGraph (Fin 3) (Fin 3)) G

/-- The identity map with one-edge paths is a subdivision model of `G` in itself. -/
@[category API, AMS 5]
lemma containsSubdivision_self (G : SimpleGraph V) : ContainsSubdivision G G := by
  refine ⟨id, fun u v h => Walk.cons h Walk.nil, ⟨Function.injective_id, fun u v h => ?_,
    fun u v h x hx => ?_, fun u₁ v₁ h₁ u₂ v₂ h₂ _ x hx => ?_⟩⟩
  · exact Walk.IsPath.cons Walk.IsPath.nil (by simpa using G.ne_of_adj h)
  · simp at hx
  · simp at hx

/-- A graph on fewer vertices than `H` contains no subdivision of `H`. -/
@[category API, AMS 5]
lemma not_containsSubdivision_of_card_lt [Fintype V] [Fintype W]
    (H : SimpleGraph W) (G : SimpleGraph V) (hcard : Fintype.card V < Fintype.card W) :
    ¬ ContainsSubdivision H G := by
  rintro ⟨f, _, hf⟩
  exact (Nat.not_le_of_gt hcard) (Fintype.card_le_of_injective f hf.injective)

/-- A graph on at most four vertices is planar. -/
@[category API, AMS 5]
lemma isPlanar_of_card_le_four [Fintype V] (G : SimpleGraph V)
    (hcard : Fintype.card V ≤ 4) : IsPlanar G := by
  constructor
  · exact not_containsSubdivision_of_card_lt _ _ (Nat.lt_succ_of_le hcard)
  · refine not_containsSubdivision_of_card_lt _ _ ?_
    have hK : Fintype.card (Fin 3 ⊕ Fin 3) = 6 := by simp
    omega

/-- $K_5$ is not planar. -/
@[category API, AMS 5]
lemma not_isPlanar_completeGraph_five : ¬ IsPlanar (⊤ : SimpleGraph (Fin 5)) := by
  intro h
  exact h.1 (containsSubdivision_self _)

/-- A **cycle packing** of `G` is a finite family of cycles of `G` whose vertex sets are
pairwise disjoint. -/
def IsCyclePacking (G : SimpleGraph V) (P : Finset (Σ v : V, G.Walk v v)) : Prop :=
  (∀ c ∈ P, c.2.IsCycle) ∧
    ∀ c ∈ P, ∀ d ∈ P, c ≠ d → ∀ x, x ∈ c.2.support → x ∉ d.2.support

/-- `S` is a **feedback vertex set** of `G` if deleting the vertices of `S` leaves an
acyclic graph. -/
def IsFeedbackVertexSet (G : SimpleGraph V) (S : Finset V) : Prop :=
  (G.induce {v | v ∉ S}).IsAcyclic

/--
**Jones' conjecture** (Kloks--Lee--Liu, 2002).

For every finite planar graph $G$, the size $\mathrm{cc}(G)$ of a minimum feedback vertex set is
at most twice the size $\mathrm{cp}(G)$ of a maximum cycle packing (a largest collection of
pairwise vertex-disjoint cycles): $\mathrm{cc}(G) \le 2\,\mathrm{cp}(G)$.

Equivalently, if $G$ is planar and has no $k + 1$ pairwise vertex-disjoint cycles, then some set
of at most $2k$ vertices meets every cycle of $G$. The conjecture is tight for wheels, and it is
known for outerplanar graphs [KLL02], subcubic planar graphs [BDMNPP19] and based planar graphs
[BG26]. The best general bound replaces $2\,\mathrm{cp}(G)$ by $3\,\mathrm{cp}(G)$.
-/
@[category research open, AMS 5]
theorem jones_conjecture :
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V), IsPlanar G →
      ∀ k : ℕ, (∀ P : Finset (Σ v : V, G.Walk v v), IsCyclePacking G P → P.card ≤ k) →
        ∃ S : Finset V, IsFeedbackVertexSet G S ∧ S.card ≤ 2 * k := by
  sorry

/-- A triangle is a cycle. -/
@[category test, AMS 5]
lemma triangle_isCycle :
    (Walk.cons (show (cycleGraph 3).Adj 0 1 by decide)
      (Walk.cons (show (cycleGraph 3).Adj 1 2 by decide)
        (Walk.cons (show (cycleGraph 3).Adj 2 0 by decide) Walk.nil))).IsCycle := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simp [Walk.isTrail_def]
  · simp
  · decide

/-- The cycle graph $C_3$ is planar. -/
@[category test, AMS 5]
theorem isPlanar_cycleGraph_three : IsPlanar (cycleGraph 3) :=
  isPlanar_of_card_le_four _ (by simp)

/-- $K_5$ is not planar. -/
@[category test, AMS 5]
theorem not_isPlanar_completeGraph_five' : ¬ IsPlanar (⊤ : SimpleGraph (Fin 5)) :=
  not_isPlanar_completeGraph_five

/-- The triangle $C_3$ is a cycle packing of size $1$ in itself. -/
@[category test, AMS 5]
theorem isCyclePacking_cycleGraph_three :
    IsCyclePacking (cycleGraph 3)
      {⟨0, Walk.cons (show (cycleGraph 3).Adj 0 1 by decide)
        (Walk.cons (show (cycleGraph 3).Adj 1 2 by decide)
          (Walk.cons (show (cycleGraph 3).Adj 2 0 by decide) Walk.nil))⟩} := by
  refine ⟨?_, ?_⟩
  · intro c hc
    rw [Finset.mem_singleton] at hc
    subst hc
    exact triangle_isCycle
  · intro c hc d hd hne
    rw [Finset.mem_singleton] at hc hd
    exact absurd (hc.trans hd.symm) hne

/-- The whole vertex set is always a feedback vertex set. -/
@[category test, AMS 5]
theorem isFeedbackVertexSet_univ [Fintype V] (G : SimpleGraph V) :
    IsFeedbackVertexSet G Finset.univ := by
  intro v c hc
  have hv : v.1 ∉ (Finset.univ : Finset V) := v.2
  exact absurd (Finset.mem_univ _) hv

end JonesConjecture
