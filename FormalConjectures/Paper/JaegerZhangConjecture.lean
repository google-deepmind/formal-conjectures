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
# The Jaeger–Zhang conjecture

*References:*
* [Jä88] F. Jaeger, *Nowhere-zero flow problems*, in Selected Topics in Graph Theory 3,
  Academic Press, 1988, 71–95.
* [Zh02] C.-Q. Zhang, *Circular flows of nearly Eulerian graphs and vertex-splitting*,
  J. Graph Theory 40 (2002), 147–161.
* [N26] R. Naserasr, *Jaeger conjecture and Jaeger–Zhang conjecture*, 2026.
  [arXiv:2611.08862](https://arxiv.org/abs/2611.08862)

The Jaeger–Zhang conjecture says that every planar graph of odd girth at least
$4k+1$ admits a homomorphism to the odd cycle $C_{2k+1}$. The case $k = 1$ is
Grötzsch's theorem. Naserasr proves the weaker bound that odd girth at least
$4k+3$ already forces such a homomorphism [N26, Corollary 5]. Whether odd girth
at least $4k+1$ suffices remains open for $k \ge 2$.

Planarity is recorded through Kuratowski's theorem: a finite graph is planar
when it contains no subdivision of $K_5$ and no subdivision of $K_{3,3}$.
-/

@[expose] public section

open SimpleGraph

namespace JaegerZhangConjecture

variable {V W : Type*}

/-- A subdivision model of `H` in `G`: branch vertices, and internally disjoint
paths for the edges of `H`. -/
structure IsSubdivisionModel (H : SimpleGraph W) (G : SimpleGraph V) (f : W → V)
    (P : ∀ w w', H.Adj w w' → G.Walk (f w) (f w')) : Prop where
  injective : Function.Injective f
  isPath : ∀ w w' h, (P w w' h).IsPath
  internal_avoid : ∀ w w' h x, x ∈ (P w w' h).support.tail.dropLast → x ∉ Set.range f
  internal_disjoint : ∀ w₁ w₁' h₁ w₂ w₂' h₂, s(w₁, w₁') ≠ s(w₂, w₂') →
    ∀ x, x ∈ (P w₁ w₁' h₁).support.tail.dropLast → x ∉ (P w₂ w₂' h₂).support.tail.dropLast

/-- `G` contains a subdivision of `H`. -/
def ContainsSubdivision (H : SimpleGraph W) (G : SimpleGraph V) : Prop :=
  ∃ (f : W → V) (P : ∀ w w', H.Adj w w' → G.Walk (f w) (f w')), IsSubdivisionModel H G f P

/-- A finite graph is planar when it contains no subdivision of $K_5$ and no
subdivision of $K_{3,3}$. -/
def IsPlanar (G : SimpleGraph V) : Prop :=
  ¬ ContainsSubdivision (⊤ : SimpleGraph (Fin 5)) G ∧
    ¬ ContainsSubdivision (completeBipartiteGraph (Fin 3) (Fin 3)) G

/-- The odd girth of `G` is at least `m` when every odd cycle has length at least `m`.
A graph with no odd cycle satisfies this for every `m`. -/
def OddGirthAtLeast (G : SimpleGraph V) (m : ℕ) : Prop :=
  ∀ ⦃v : V⦄ (c : G.Walk v v), c.IsCycle → Odd c.length → m ≤ c.length

/-- `G` admits a homomorphism to the odd cycle $C_{2k+1}$. -/
def HomToOddCycle (G : SimpleGraph V) (k : ℕ) : Prop :=
  Nonempty (G →g cycleGraph (2 * k + 1))

/--
**The Jaeger–Zhang conjecture.**

Every planar graph of odd girth at least $4k+1$ admits a homomorphism to
$C_{2k+1}$.

*References:* [Jä88], [Zh02], [N26]. The case $k = 1$ is Grötzsch's theorem.
Naserasr proves the statement with odd girth at least $4k+3$ [N26, Corollary 5].
-/
@[category research open, AMS 5]
theorem jaeger_zhang_conjecture :
    ∀ (k : ℕ), 1 ≤ k →
      ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
        IsPlanar G → OddGirthAtLeast G (4 * k + 1) → HomToOddCycle G k := by
  sorry

/-- The identity is a homomorphism from a graph to itself. -/
@[category API, AMS 5]
theorem homToOddCycle_cycleGraph_self (k : ℕ) :
    HomToOddCycle (cycleGraph (2 * k + 1)) k :=
  ⟨Hom.id⟩

/-- The $5$-cycle has odd girth at least $5$. -/
@[category test, AMS 5]
theorem oddGirthAtLeast_cycleGraph_five : OddGirthAtLeast (cycleGraph 5) 5 := by
  intro v c hc hodd
  have hle : c.length ≤ 5 := by
    have := hc.support_nodup.length_le_card
    have hlen : c.support.tail.length = c.length := by
      rw [List.length_tail, Walk.length_support]
      omega
    simpa [hlen, Fintype.card_fin] using this
  have hge : 3 ≤ c.length := hc.three_le_length
  have : c.length = 3 ∨ c.length = 5 := by
    obtain ⟨t, ht⟩ := hodd
    omega
  rcases this with h3 | h5
  · -- A $3$-cycle in $C_5$ would be a triangle, which $C_5$ does not have.
    obtain ⟨f⟩ := (cycleGraph_isContained_iff (n := 3) (by decide)).2 ⟨v, c, hc, h3⟩
    have htri : ∀ a b d : Fin 5,
        ¬ ((cycleGraph 5).Adj a b ∧ (cycleGraph 5).Adj b d ∧ (cycleGraph 5).Adj d a) := by
      decide
    exact (htri (f 0) (f 1) (f 2) ⟨
      f.toHom.map_rel (by decide),
      f.toHom.map_rel (by decide),
      f.toHom.map_rel (by decide)⟩).elim
  · omega

/-- The $5$-cycle admits a homomorphism to itself. -/
@[category test, AMS 5]
theorem homToOddCycle_cycleGraph_five : HomToOddCycle (cycleGraph 5) 2 :=
  homToOddCycle_cycleGraph_self 2

/-- $K_5$ contains a subdivision of itself, so it is not planar. -/
@[category test, AMS 5]
theorem not_isPlanar_completeGraph_five : ¬ IsPlanar (⊤ : SimpleGraph (Fin 5)) := by
  intro h
  let P : ∀ w w', (⊤ : SimpleGraph (Fin 5)).Adj w w' →
      (⊤ : SimpleGraph (Fin 5)).Walk (id w) (id w') :=
    fun _ _ hadj => Walk.cons hadj Walk.nil
  refine h.1 ⟨id, P, ⟨Function.injective_id, ?_, ?_, ?_⟩⟩
  · intro w w' hadj
    simp [P, Walk.isPath_def, Walk.support_cons, hadj.ne]
  · intro w w' hadj x hx
    simp [P] at hx
  · intro w₁ w₁' h₁ w₂ w₂' h₂ hne x hx
    simp [P] at hx

/-- A path is planar: it has no subdivision of $K_5$. -/
@[category test, AMS 5]
theorem isPlanar_pathGraph_three : IsPlanar (pathGraph 3) := by
  constructor
  · rintro ⟨f, P, hf⟩
    -- Five branch vertices cannot sit on three vertices.
    have : Fintype.card (Fin 5) ≤ Fintype.card (Fin 3) :=
      Fintype.card_le_of_injective f hf.injective
    simp at this
  · rintro ⟨f, P, hf⟩
    have : Fintype.card (Fin 3 ⊕ Fin 3) ≤ Fintype.card (Fin 3) :=
      Fintype.card_le_of_injective f hf.injective
    simp at this

/-- The empty graph has odd girth at least every integer, since it has no cycle. -/
@[category test, AMS 5]
theorem oddGirthAtLeast_bot (m : ℕ) : OddGirthAtLeast (⊥ : SimpleGraph (Fin 3)) m := by
  intro v c hc hodd
  cases c with
  | nil => exact (hc.ne_nil rfl).elim
  | cons hadj _ => exact hadj.elim

end JaegerZhangConjecture
