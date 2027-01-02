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
# Zhang's Hamiltonian weight conjecture

A $(1,2)$-weight of a cubic graph is eulerian when the total weight of every edge cut is
even. A faithful circuit cover of a weighted graph is a family of circuits that covers each
edge $e$ exactly $w(e)$ times. A $(1,2)$-eulerian weight is a Hamilton weight when it has a
faithful circuit cover and every faithful circuit cover is a pair of Hamilton circuits.

Zhang conjectured that every $3$-connected cubic graph with a Hamilton weight arises from
$K_4$ by a sequence of $\Delta$-$Y$ operations. Lai and Zhang proved the conjecture for
graphs with no Petersen minor. The $\Delta$-$Y$ operations used here are the two directions
of Lai and Zhang: $Y \to \Delta$ expands a cubic vertex to a triangle, and $\Delta \to Y$
contracts a triangle whose three external neighbours are distinct.

*References:*
- [West, Zhang's Hamiltonian Weight Conjecture](https://dwest.web.illinois.edu/openp/cqhamwt.html)
- [Lai–Zhang, J. Graph Theory 38 (2001)](https://doi.org/10.1002/jgt.10003)
- [Zhang, Discrete Math. 234 (2001)](https://doi.org/10.1016/S0012-365X(00)00077-7)
- [Zhang, J. Combin. Theory Ser. B 120 (2016)](https://math.wvu.edu/~cqzhang/Publication-files/my-paper/JCTB-2016-CCII)
-/

@[expose] public section

namespace ZhangHamiltonianWeight

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A $(1,2)$-weight assigns $1$ or $2$ to every edge. -/
def IsOneTwoWeight (G : SimpleGraph V) (w : Sym2 V → ℕ) : Prop :=
  ∀ e ∈ G.edgeSet, w e = 1 ∨ w e = 2

/-- The weighted degree of a vertex. -/
def weightedDegree (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → ℕ) (v : V) : ℕ :=
  ∑ u ∈ G.neighborFinset v, w s(v, u)

/-- A $(1,2)$-weight is eulerian when every vertex has even weighted degree. For a finite
graph this is equivalent to every edge cut having even total weight. -/
def IsEulerianWeight (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → ℕ) : Prop :=
  IsOneTwoWeight G w ∧ ∀ v, Even (weightedDegree G w v)

/-- A faithful circuit cover of `(G, w)` is a finite family of circuits that covers each
edge `e` exactly `w e` times. -/
def IsFaithfulCircuitCover (G : SimpleGraph V) (w : Sym2 V → ℕ) {k : ℕ}
    (u : Fin k → V) (c : ∀ i, G.Walk (u i) (u i)) : Prop :=
  (∀ i, (c i).IsCycle) ∧
    ∀ e ∈ G.edgeSet, (univ.filter fun i => e ∈ (c i).edges).card = w e

/-- A Hamilton weight is a $(1,2)$-eulerian weight that has a faithful circuit cover, and
every faithful circuit cover is a pair of Hamilton circuits. -/
def IsHamiltonWeight (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → ℕ) : Prop :=
  IsEulerianWeight G w ∧
    (∃ (k : ℕ) (u : Fin k → V) (c : ∀ i, G.Walk (u i) (u i)),
      IsFaithfulCircuitCover G w u c) ∧
    ∀ (k : ℕ) (u : Fin k → V) (c : ∀ i, G.Walk (u i) (u i)),
      IsFaithfulCircuitCover G w u c →
        k = 2 ∧ ∀ i, (c i).IsHamiltonianCycle

/-- Vertices after the $Y \to \Delta$ expansion of `v`: the remaining old vertices, together
with three new triangle vertices. -/
abbrev YToDeltaVertex (V : Type*) (v : V) := {u : V // u ≠ v} ⊕ Fin 3

/-- The $Y \to \Delta$ operation expands the cubic vertex `v` to a triangle on three new
vertices. The three neighbours `a`, `b` and `c` of `v` are joined to those new vertices. -/
def yToDelta (G : SimpleGraph V) (v a b c : V) : SimpleGraph (YToDeltaVertex V v) :=
  fromRel fun x y =>
    match x, y with
    | .inl x, .inl y => G.Adj x.1 y.1
    | .inr i, .inr j => i ≠ j
    | .inl x, .inr i =>
        (i = 0 ∧ x.1 = a) ∨ (i = 1 ∧ x.1 = b) ∨ (i = 2 ∧ x.1 = c)
    | .inr i, .inl x =>
        (i = 0 ∧ x.1 = a) ∨ (i = 1 ∧ x.1 = b) ∨ (i = 2 ∧ x.1 = c)

/-- Vertices after the $\Delta \to Y$ contraction of a triangle: the vertices outside the
triangle, together with one new vertex. -/
abbrev DeltaToYVertex (V : Type*) (t0 t1 t2 : V) :=
  {u : V // u ≠ t0 ∧ u ≠ t1 ∧ u ≠ t2} ⊕ Unit

/-- The $\Delta \to Y$ operation contracts the triangle `t0 t1 t2` to a single new vertex
adjacent to the three external neighbours `n0`, `n1` and `n2`. -/
def deltaToY (G : SimpleGraph V) (t0 t1 t2 n0 n1 n2 : V) :
    SimpleGraph (DeltaToYVertex V t0 t1 t2) :=
  fromRel fun x y =>
    match x, y with
    | .inl x, .inl y => G.Adj x.1 y.1
    | .inr _, .inr _ => False
    | .inl x, .inr _ => x.1 = n0 ∨ x.1 = n1 ∨ x.1 = n2
    | .inr _, .inl x => x.1 = n0 ∨ x.1 = n1 ∨ x.1 = n2

/-- A cubic triangle is contractible in a simple graph when each triangle vertex has a
unique neighbour outside the triangle and those three neighbours are distinct. -/
def IsContractibleTriangle (G : SimpleGraph V) (t0 t1 t2 n0 n1 n2 : V) : Prop :=
  t0 ≠ t1 ∧ t0 ≠ t2 ∧ t1 ≠ t2 ∧
    G.Adj t0 t1 ∧ G.Adj t0 t2 ∧ G.Adj t1 t2 ∧
    n0 ≠ t0 ∧ n0 ≠ t1 ∧ n0 ≠ t2 ∧
    n1 ≠ t0 ∧ n1 ≠ t1 ∧ n1 ≠ t2 ∧
    n2 ≠ t0 ∧ n2 ≠ t1 ∧ n2 ≠ t2 ∧
    n0 ≠ n1 ∧ n0 ≠ n2 ∧ n1 ≠ n2 ∧
    G.Adj t0 n0 ∧ G.Adj t1 n1 ∧ G.Adj t2 n2 ∧
    (∀ x, G.Adj t0 x → x = t1 ∨ x = t2 ∨ x = n0) ∧
    (∀ x, G.Adj t1 x → x = t0 ∨ x = t2 ∨ x = n1) ∧
    (∀ x, G.Adj t2 x → x = t0 ∨ x = t1 ∨ x = n2)

/-- Graphs arising from $K_4$ by a sequence of $\Delta$-$Y$ operations, in both directions
used by Lai and Zhang, up to isomorphism. -/
inductive ArisesFromK4 : ∀ {V : Type} [Fintype V] [DecidableEq V], SimpleGraph V → Prop where
  | k4 : ArisesFromK4 (⊤ : SimpleGraph (Fin 4))
  | ofIso {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
      {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
      ArisesFromK4 G → ArisesFromK4 H
  | yToDelta {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
      (v a b c : V) (ha : G.Adj v a) (hb : G.Adj v b) (hc : G.Adj v c)
      (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
      (hneigh : ∀ x, G.Adj v x → x = a ∨ x = b ∨ x = c) :
      ArisesFromK4 G → ArisesFromK4 (yToDelta G v a b c)
  | deltaToY {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
      (t0 t1 t2 n0 n1 n2 : V) (ht : IsContractibleTriangle G t0 t1 t2 n0 n1 n2) :
      ArisesFromK4 G → ArisesFromK4 (deltaToY G t0 t1 t2 n0 n1 n2)

/-! ### Sanity checks -/

/-- $K_4$ is $3$-regular. -/
@[category API, AMS 5]
theorem completeGraph_four_cubic :
    (⊤ : SimpleGraph (Fin 4)).IsRegularOfDegree 3 :=
  IsRegularOfDegree.top

/-- $K_4$ is $3$-connected. -/
@[category API, AMS 5]
theorem isKConnected_completeGraph_four :
    IsKConnected (⊤ : SimpleGraph (Fin 4)) 3 := by
  constructor
  · decide
  · intro S hS
    have hcompl : (Sᶜ).card = 4 - S.card := by
      rw [Finset.card_compl, Fintype.card_fin]
    have hne : Nonempty ↥((↑S : Set (Fin 4))ᶜ) := by
      obtain ⟨x, hx⟩ : (Sᶜ).Nonempty := by
        rw [← Finset.card_pos, hcompl]
        omega
      exact ⟨⟨x, by simpa using hx⟩⟩
    have htop : (⊤ : SimpleGraph (Fin 4)).induce ((↑S : Set (Fin 4))ᶜ) = ⊤ := by
      ext x y
      simp [top_adj]
    rw [htop]
    exact connected_top_iff.2 hne

/-- The constant weight $1$ is not eulerian on $K_4$, because every weighted degree is $3$. -/
@[category API, AMS 5]
theorem not_isEulerianWeight_one_completeGraph_four :
    ¬ IsEulerianWeight (⊤ : SimpleGraph (Fin 4)) (fun _ => 1) := by
  intro h
  have hdeg : weightedDegree (⊤ : SimpleGraph (Fin 4)) (fun _ => 1) 0 = 3 := by
    simp [weightedDegree, neighborFinset_eq_filter, top_adj]
    decide
  have := h.2 0
  rw [hdeg] at this
  exact (by decide : ¬ Even 3) this

/-- Expanding one vertex of $K_4$ by $Y \to \Delta$ produces a graph on $6$ vertices. -/
@[category API, AMS 5]
theorem card_yToDelta_completeGraph_four :
    Fintype.card (YToDeltaVertex (Fin 4) 0) = 6 := by
  simp [YToDeltaVertex]

/-- Every Hamilton weight is a $(1,2)$-eulerian weight. -/
@[category API, AMS 5]
theorem isEulerianWeight_of_isHamiltonWeight
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → ℕ)
    (h : IsHamiltonWeight G w) : IsEulerianWeight G w :=
  h.1

/--
**Zhang's Hamiltonian weight conjecture.**

Every $3$-connected $3$-regular graph that has a Hamilton weight arises from $K_4$ by a
sequence of $\Delta$-$Y$ operations.
-/
@[category research open, AMS 5]
theorem zhang_hamiltonian_weight
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : IsKConnected G 3) (hcubic : G.IsRegularOfDegree 3)
    (hweight : ∃ w : Sym2 V → ℕ, IsHamiltonWeight G w) :
    ArisesFromK4 G := by
  sorry

end ZhangHamiltonianWeight
