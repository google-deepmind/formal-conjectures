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

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

@[expose] public section

namespace SimpleGraph
open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The maximum cardinality among all independent sets `s`
    that maximize the quantity `|s| - |N(s)|`, where `N(s)`
    is the neighborhood of the set `s`. -/
noncomputable def aprime (G : SimpleGraph α) [DecidableRel G.Adj] : ℝ :=
  letI indep_sets : Finset (Finset α) := univ.powerset.filter (fun s => G.IsIndepSet (s : Set α))
  letI diff (s : Finset α) : ℤ := (s.card : ℤ) - (⋃ v ∈ (s : Set α), G.neighborSet v).toFinset.card
  letI max_diff := (indep_sets.image diff).max
  letI critical_sets := indep_sets.filter (fun s ↦ diff s = max_diff.getD 0)
  letI max_card := (critical_sets.image Finset.card).max
  (max_card.getD 0 : ℝ)

/-- Independence number of the neighbourhood of `v`. -/
noncomputable def indepNeighborsCard (G : SimpleGraph α) (v : α) : ℕ :=
  (G.induce (G.neighborSet v)).indepNum

/-- The same quantity as a real number. -/
noncomputable def indepNeighbors (G : SimpleGraph α) (v : α) : ℝ :=
  (indepNeighborsCard G v : ℝ)

/-- Average of `indepNeighbors` over all vertices. -/
noncomputable def averageIndepNeighbors (G : SimpleGraph α) : ℝ :=
  (∑ v ∈ Finset.univ, indepNeighbors G v) / (Fintype.card α : ℝ)

/-- Abbreviation for the average independence number of the neighborhoods.
-/
noncomputable abbrev l (G : SimpleGraph α) : ℝ := averageIndepNeighbors G

/-- The same quantity under a different name, used in some conjectures.
-/
noncomputable abbrev l_avg (G : SimpleGraph α) : ℝ := averageIndepNeighbors G

/-- Computable independence number via powerset enumeration. -/
def computable_indep_num (G : SimpleGraph α) [DecidableRel G.Adj] : ℕ :=
  (Finset.univ.powerset.filter (fun s : Finset α =>
    ∀ u ∈ s, ∀ v ∈ s, u ≠ v → ¬G.Adj u v)).sup Finset.card

/-- Equivalence between computable and noncomputable independence number. -/
theorem indep_num_eq_computable (G : SimpleGraph α) [DecidableRel G.Adj] :
    G.indepNum = computable_indep_num G := by
  unfold SimpleGraph.indepNum SimpleGraph.computable_indep_num
  apply le_antisymm
  · apply csSup_le
    · refine ⟨0, ∅, ?_, rfl⟩
      simp [SimpleGraph.IsIndepSet]
    · rintro n ⟨s, hs⟩
      calc n = s.card := hs.card_eq.symm
        _ ≤ _ := Finset.le_sup ?_
      simp only [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨Finset.subset_univ _, fun u hu v hv huv =>
        hs.isIndepSet (Finset.mem_coe.mpr hu) (Finset.mem_coe.mpr hv) huv⟩
  · apply Finset.sup_le
    intro s hs
    apply le_csSup
    · exact ⟨Fintype.card α, fun n ⟨s, hs⟩ => hs.card_eq ▸ s.card_le_univ⟩
    · simp only [Set.mem_ofPred_eq]
      exact ⟨s, ⟨fun x hx y hy hne =>
        (Finset.mem_filter.mp hs).2 x (Finset.mem_coe.mp hx) y (Finset.mem_coe.mp hy) hne,
        rfl⟩⟩

/-- Maximum local independence number over all vertices.
    For each vertex, we compute the independence number of the subgraph
    induced by its neighbors, and take the maximum over all vertices. -/
noncomputable def maxLocalIndependence (G : SimpleGraph α) : ℕ :=
  let locals := Finset.univ.image (fun v => (G.induce (G.neighborSet v)).indepNum)
  (locals.max).getD 0

/-- Minimum local independence number over all vertices.
    For each vertex, we compute the independence number of the subgraph
    induced by its neighbors, and take the minimum over all vertices. -/
noncomputable def minLocalIndependence (G : SimpleGraph α) : ℕ :=
  let locals := Finset.univ.image (fun v => (G.induce (G.neighborSet v)).indepNum)
  (locals.min).getD 0

/-- Edges of `G` whose two endpoints lie in `S`. -/
def internalEdges (G : SimpleGraph α) [DecidableRel G.Adj] (S : Finset α) :
    Finset (Sym2 α) :=
  G.edgeFinset.filter fun e => e.toFinset ⊆ S

/-- A vertex set is 2-independent when its induced graph has maximum degree
at most one. -/
def IsTwoIndependent (G : SimpleGraph α) [DecidableRel G.Adj] (S : Finset α) : Prop :=
  ∀ v ∈ S, (S.filter fun w => G.Adj v w).card ≤ 1

/-- Maximum cardinality of an independent subset contained in `B`. -/
noncomputable def indepNumOn (G : SimpleGraph α) [DecidableRel G.Adj]
    (B : Finset α) : ℕ :=
  by
    classical
    exact (B.powerset.filter fun (A : Finset α) => G.IsIndepSet (A : Set α)).sup card

/-- Maximum cardinality of a 2-independent vertex set. -/
noncomputable def alphaTwo (G : SimpleGraph α) [DecidableRel G.Adj] : ℕ :=
  by
    classical
    exact (Finset.univ.powerset.filter fun S => IsTwoIndependent G S).sup card

/-- The set of vertices of degree at most two. -/
def lowDegreeLayer (G : SimpleGraph α) [DecidableRel G.Adj] : Finset α :=
  Finset.univ.filter fun v => G.degree v ≤ 2

/-! ### Local neighbourhood independence lower bounds -/

/-- Any independent set contained in the neighbourhood of `v` has cardinality at most
`indepNeighborsCard G v`. -/
lemma card_le_indepNeighborsCard (G : SimpleGraph α) {v : α} {A : Finset α}
    (hI : G.IsIndepSet (A : Set α)) (hN : ∀ x ∈ A, G.Adj v x) :
    A.card ≤ indepNeighborsCard G v := by
  classical
  let A' : Finset (G.neighborSet v) :=
    A.attach.image fun x => ⟨x.1, hN x.1 x.2⟩
  have hcard : A'.card = A.card := by
    rw [Finset.card_image_of_injective]
    · exact Finset.card_attach
    · intro x y hxy
      exact Subtype.ext (congrArg (Subtype.val : G.neighborSet v → α) hxy)
  have hInd : (G.induce (G.neighborSet v)).IsIndepSet (A' : Set (G.neighborSet v)) := by
    intro x hx y hy hne
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨a, -, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨b, -, rfl⟩
    have hab : a.1 ≠ b.1 := fun h => hne (Subtype.ext h)
    exact hI a.2 b.2 hab
  have hle : A'.card ≤ (G.induce (G.neighborSet v)).indepNum := by
    apply le_csSup
    · exact ⟨Fintype.card (G.neighborSet v), fun n ⟨s, hs⟩ => hs.card_eq ▸ s.card_le_univ⟩
    · exact ⟨A', hInd, rfl⟩
  simpa [indepNeighborsCard, hcard] using hle

/-- `indepNumOn G (U.filter (G.Adj v))` is bounded above by `indepNeighborsCard G v`. -/
lemma indepNumOn_filter_adj_le_indepNeighborsCard (G : SimpleGraph α) [DecidableRel G.Adj]
    (U : Finset α) (v : α) :
    indepNumOn G (U.filter (G.Adj v)) ≤ indepNeighborsCard G v := by
  classical
  unfold indepNumOn
  apply Finset.sup_le
  intro A hA
  simp only [Finset.mem_filter, Finset.mem_powerset] at hA
  exact card_le_indepNeighborsCard G hA.2 fun x hx => (Finset.mem_filter.mp (hA.1 hx)).2

omit [Fintype α] in
/-- Monotonicity of `indepNumOn` in the ground set. -/
lemma indepNumOn_mono (G : SimpleGraph α) [DecidableRel G.Adj] {B₁ B₂ : Finset α}
    (h : B₁ ⊆ B₂) : indepNumOn G B₁ ≤ indepNumOn G B₂ := by
  classical
  unfold indepNumOn
  apply Finset.sup_mono
  intro A hA
  simp only [Finset.mem_filter, Finset.mem_powerset] at hA ⊢
  exact ⟨hA.1.trans h, hA.2⟩

omit [Fintype α] in
/-- Any independent subset of `B` bounds `indepNumOn G B` from below. -/
lemma card_le_indepNumOn (G : SimpleGraph α) [DecidableRel G.Adj] {B A : Finset α}
    (hAB : A ⊆ B) (hI : G.IsIndepSet (A : Set α)) : A.card ≤ indepNumOn G B := by
  classical
  unfold indepNumOn
  exact Finset.le_sup (f := Finset.card) (by simp [hAB, hI])

/-- In a connected graph on at least two vertices, every vertex has local neighbourhood
independence number at least `1`. -/
lemma one_le_indepNeighborsCard_of_connected (G : SimpleGraph α) (h : G.Connected)
    (hn : 1 < Fintype.card α) (v : α) : 1 ≤ indepNeighborsCard G v := by
  have hnt : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp hn
  obtain ⟨w, hvw⟩ := exists_ne v
  obtain ⟨p⟩ := h.preconnected v w
  cases p with
  | nil => exact absurd rfl hvw
  | @cons _ u _ hadj _ =>
    have h1 := card_le_indepNeighborsCard G (v := v) (A := {u})
      (by simp [SimpleGraph.IsIndepSet]) (by simpa using hadj)
    simpa using h1

omit [Fintype α] in
/-- In any connected induced subgraph on `U` (`|U| ≥ 2`) and any independent set `I ⊆ U`,
`∑ v ∈ U, (indepNumOn G (U.filter (G.Adj v)) - 1) ≥ |I| - 1`. -/
private lemma card_sub_one_le_sum_indepNumOn_sub_one (G : SimpleGraph α) [DecidableRel G.Adj] :
    ∀ n : ℕ, ∀ U : Finset α, U.card = n → (G.induce (U : Set α)).Connected → 2 ≤ U.card →
      ∀ I : Finset α, I ⊆ U → G.IsIndepSet (I : Set α) →
        I.card - 1 ≤ ∑ v ∈ U, (indepNumOn G (U.filter (G.Adj v)) - 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro U hUn hU hU2 I hIU hI
    classical
    by_cases hI1 : I.card ≤ 1
    · omega
    push Not at hI1
    -- Since `G[U]` is connected and `|I| ≥ 2`, `I` cannot be all of `U`.
    have hne : I ≠ U := by
      intro hEq
      subst hEq
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < I.card)
      obtain ⟨y, hy, hxy⟩ := Finset.exists_mem_ne (by omega : 1 < I.card) x
      obtain ⟨p⟩ := hU.preconnected ⟨x, hx⟩ ⟨y, hy⟩
      cases p with
      | nil => exact absurd rfl hxy
      | @cons _ z _ hadj _ =>
        exact hI hx z.2 (fun h => hadj.ne (Subtype.ext h)) hadj
    have hssub : I ⊂ U := Finset.ssubset_iff_subset_ne.mpr ⟨hIU, hne⟩
    obtain ⟨u, huU, huI⟩ := Finset.exists_of_ssubset hssub
    let U' : Finset α := U.erase u
    let H := G.induce (U' : Set α)
    let _ : Fintype H.ConnectedComponent :=
      Fintype.ofSurjective H.connectedComponentMk Quot.exists_rep
    let compFinset : H.ConnectedComponent → Finset α := fun c =>
      U'.filter fun x => ∃ hx : x ∈ U', H.connectedComponentMk ⟨x, hx⟩ = c
    -- Every component of `G[U \ {u}]` has a vertex adjacent to `u` in `G`.
    have hex_adj : ∀ c : H.ConnectedComponent, ∃ w ∈ compFinset c, G.Adj u w := by
      intro c
      obtain ⟨y, hy⟩ := c.exists_rep
      have hyU : y.1 ∈ U := (Finset.mem_erase.mp y.2).2
      have huy_ne : u ≠ y.1 := (Finset.mem_erase.mp y.2).1.symm
      obtain ⟨q⟩ := hU.preconnected ⟨u, huU⟩ ⟨y.1, hyU⟩
      let p := q.toPath
      have hfirst : ∀ {b : (U : Set α)} (wk : (G.induce (U : Set α)).Walk ⟨u, huU⟩ b),
          wk.IsPath → u ≠ b.1 → ∃ (z : (U : Set α)) (r : (G.induce (U : Set α)).Walk z b),
            G.Adj u z.1 ∧ ⟨u, huU⟩ ∉ r.support := by
        intro b wk hwk hne'
        cases wk with
        | nil => exact absurd rfl hne'
        | @cons _ z _ hadj r =>
          rw [Walk.cons_isPath_iff] at hwk
          exact ⟨z, r, hadj, hwk.2⟩
      obtain ⟨z, r, hadj, hno_u⟩ := hfirst p.1 p.2 huy_ne
      have hzu : z.1 ≠ u := hadj.ne.symm
      have hzU' : z.1 ∈ U' := Finset.mem_erase.mpr ⟨hzu, z.2⟩
      have hr_reach : H.Reachable ⟨z.1, hzU'⟩ y := by
        have hlift : ∀ {a b : (U : Set α)} (wk : (G.induce (U : Set α)).Walk a b),
            ⟨u, huU⟩ ∉ wk.support → (ha : a.1 ∈ U') → (hb : b.1 ∈ U') →
            H.Reachable ⟨a.1, ha⟩ ⟨b.1, hb⟩ := by
          intro a b wk
          induction wk with
          | nil => intro _ ha hb; exact Reachable.refl _
          | @cons a₁ a₂ a₃ hadj' w' ihw =>
            intro hnu ha₁ ha₃
            have ha₂ne : a₂ ≠ ⟨u, huU⟩ := fun h =>
              hnu (List.mem_cons_of_mem _ (h ▸ w'.start_mem_support))
            have ha₂U' : a₂.1 ∈ U' :=
              Finset.mem_erase.mpr ⟨fun h => ha₂ne (Subtype.ext h), a₂.2⟩
            have hnu' : ⟨u, huU⟩ ∉ w'.support := fun h => hnu (List.mem_cons_of_mem _ h)
            have hadjH : H.Adj ⟨a₁.1, ha₁⟩ ⟨a₂.1, ha₂U'⟩ := hadj'
            exact (Adj.reachable hadjH).trans (ihw hnu' ha₂U' ha₃)
        exact hlift r hno_u hzU' y.2
      refine ⟨z.1, ?_, hadj⟩
      simp only [compFinset, Finset.mem_filter]
      refine ⟨hzU', hzU', ?_⟩
      rw [← hy]
      exact ConnectedComponent.sound hr_reach
    choose w hw_mem hw_adj using hex_adj
    -- The chosen neighbours form an independent set of size `|ConnectedComponent H|` in `N_U(u)`.
    have hw_inj : Function.Injective w := by
      intro c₁ c₂ heq
      have h1 := (Finset.mem_filter.mp (hw_mem c₁)).2
      have h2 := (Finset.mem_filter.mp (hw_mem c₂)).2
      rcases h1 with ⟨hx1, hc1⟩
      rcases h2 with ⟨hx2, hc2⟩
      rw [← hc1, ← hc2]
      congr 1
      exact Subtype.ext heq
    have hw_indep : G.IsIndepSet ((Finset.univ.image w : Finset α) : Set α) := by
      intro x hx y hy hxy
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨c₁, -, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨c₂, -, rfl⟩
      intro hadj
      have h1 := (Finset.mem_filter.mp (hw_mem c₁)).2
      have h2 := (Finset.mem_filter.mp (hw_mem c₂)).2
      rcases h1 with ⟨hx1, hc1⟩
      rcases h2 with ⟨hx2, hc2⟩
      have hceq : c₁ = c₂ := by
        rw [← hc1, ← hc2]
        exact ConnectedComponent.sound (Adj.reachable hadj)
      exact hxy (congrArg w hceq)
    have hcard_u : Fintype.card H.ConnectedComponent ≤ indepNumOn G (U.filter (G.Adj u)) := by
      have hle := card_le_indepNumOn G (B := U.filter (G.Adj u))
        (A := Finset.univ.image w)
        (by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨c, -, rfl⟩
          exact Finset.mem_filter.mpr
            ⟨(Finset.mem_erase.mp (Finset.mem_filter.mp (hw_mem c)).1).2, hw_adj c⟩)
        hw_indep
      rwa [Finset.card_image_of_injective _ hw_inj, Finset.card_univ] at hle
    -- Partition `U'` and `I` across the connected components of `H`.
    have hpart_U' : U' = Finset.univ.biUnion compFinset := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, compFinset, Finset.mem_filter]
      exact ⟨fun hx => ⟨H.connectedComponentMk ⟨x, hx⟩, hx, hx, rfl⟩, fun ⟨_, hx, _⟩ => hx⟩
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset H.ConnectedComponent) compFinset := by
      intro c₁ _ c₂ _ hne
      change Disjoint (compFinset c₁) (compFinset c₂)
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases (Finset.mem_filter.mp hx1).2 with ⟨h1, hc1⟩
      rcases (Finset.mem_filter.mp hx2).2 with ⟨h2, hc2⟩
      exact hne (hc1.symm.trans hc2)
    have hIU' : I ⊆ U' := Finset.subset_erase.mpr ⟨hIU, huI⟩
    have hI_sum : ∑ c : H.ConnectedComponent, (I ∩ compFinset c).card = I.card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext x
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter]
        constructor
        · rintro ⟨_, hxI, _⟩; exact hxI
        · intro hxI
          have hxU' := hIU' hxI
          rw [hpart_U'] at hxU'
          rcases Finset.mem_biUnion.mp hxU' with ⟨c, -, hxc⟩
          exact ⟨c, hxI, hxc⟩
      · intro c₁ _ c₂ _ hne
        exact (hdisj (Finset.mem_univ c₁) (Finset.mem_univ c₂) hne).mono
          Finset.inter_subset_right Finset.inter_subset_right
    -- Bound each component `compFinset c` in `ℤ` to handle empty `I ∩ compFinset c` uniformly.
    have hcomp_bound : ∀ c : H.ConnectedComponent,
        ((I ∩ compFinset c).card : ℤ) - 1 ≤
          ∑ v ∈ compFinset c, ((indepNumOn G (U.filter (G.Adj v)) - 1 : ℕ) : ℤ) := by
      intro c
      by_cases hc2 : 2 ≤ (compFinset c).card
      · have hsubU : compFinset c ⊆ U := fun x hx =>
          (Finset.mem_erase.mp (Finset.mem_filter.mp hx).1).2
        have hlt : (compFinset c).card < n := by
          rw [← hUn]
          have hsubU' : compFinset c ⊆ U' := fun x hx => (Finset.mem_filter.mp hx).1
          exact lt_of_le_of_lt (Finset.card_le_card hsubU') (Finset.card_erase_lt_of_mem huU)
        have hconn : (G.induce (compFinset c : Set α)).Connected := by
          have : Nonempty (compFinset c : Set α) := by
            obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (compFinset c).card)
            exact ⟨⟨x, hx⟩⟩
          refine ⟨fun a b => ?_⟩
          rcases (Finset.mem_filter.mp a.2).2 with ⟨ha', hca⟩
          rcases (Finset.mem_filter.mp b.2).2 with ⟨hb', hcb⟩
          have hreach : H.Reachable ⟨a.1, ha'⟩ ⟨b.1, hb'⟩ :=
            ConnectedComponent.exact (hca.trans hcb.symm)
          obtain ⟨wk⟩ := hreach
          have hlift : ∀ {x y : (U' : Set α)} (p : H.Walk x y)
              (hx : H.connectedComponentMk x = c),
              (G.induce (compFinset c : Set α)).Reachable
                ⟨x.1, Finset.mem_filter.mpr ⟨x.2, x.2, hx⟩⟩
                ⟨y.1, Finset.mem_filter.mpr ⟨y.2, y.2,
                  (ConnectedComponent.sound p.reachable).symm.trans hx⟩⟩ := by
            intro x y p
            induction p with
            | nil => intro _; exact Reachable.refl _
            | @cons x₁ x₂ x₃ hadj wk' ihw =>
              intro hx₁
              have hx₂ : H.connectedComponentMk x₂ = c :=
                (ConnectedComponent.sound (Adj.reachable hadj)).symm.trans hx₁
              have hadjC : (G.induce (compFinset c : Set α)).Adj
                  ⟨x₁.1, Finset.mem_filter.mpr ⟨x₁.2, x₁.2, hx₁⟩⟩
                  ⟨x₂.1, Finset.mem_filter.mpr ⟨x₂.2, x₂.2, hx₂⟩⟩ := hadj
              exact (Adj.reachable hadjC).trans (ihw hx₂)
          exact hlift wk hca
        have hih := ih (compFinset c).card hlt (compFinset c) rfl hconn hc2
          (I ∩ compFinset c) Finset.inter_subset_right
          (hI.mono (Finset.coe_subset.mpr Finset.inter_subset_left))
        have hmono : ∑ v ∈ compFinset c, (indepNumOn G ((compFinset c).filter (G.Adj v)) - 1) ≤
            ∑ v ∈ compFinset c, (indepNumOn G (U.filter (G.Adj v)) - 1) :=
          Finset.sum_le_sum fun v _ =>
            Nat.sub_le_sub_right (indepNumOn_mono G (Finset.filter_subset_filter _ hsubU)) 1
        have hnat := hih.trans hmono
        have hcast : (((I ∩ compFinset c).card - 1 : ℕ) : ℤ) ≤
            ∑ v ∈ compFinset c, ((indepNumOn G (U.filter (G.Adj v)) - 1 : ℕ) : ℤ) := by
          rw [← Nat.cast_sum]
          exact Nat.cast_le.mpr hnat
        omega
      · have hle1 : (I ∩ compFinset c).card ≤ 1 :=
          (Finset.card_le_card Finset.inter_subset_right).trans (by omega)
        have hnonneg : (0 : ℤ) ≤
            ∑ v ∈ compFinset c, ((indepNumOn G (U.filter (G.Adj v)) - 1 : ℕ) : ℤ) :=
          Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
        omega
    -- Sum over `u` and all connected components in `ℤ`.
    have hsum_U : (∑ v ∈ U, ((indepNumOn G (U.filter (G.Adj v)) - 1 : ℕ) : ℤ)) =
        ((indepNumOn G (U.filter (G.Adj u)) - 1 : ℕ) : ℤ) +
          ∑ c : H.ConnectedComponent,
            ∑ v ∈ compFinset c, ((indepNumOn G (U.filter (G.Adj v)) - 1 : ℕ) : ℤ) := by
      calc (∑ v ∈ U, ((indepNumOn G (U.filter (G.Adj v)) - 1 : ℕ) : ℤ))
          = ((indepNumOn G (U.filter (G.Adj u)) - 1 : ℕ) : ℤ) +
              ∑ v ∈ U', ((indepNumOn G (U.filter (G.Adj v)) - 1 : ℕ) : ℤ) :=
            (Finset.add_sum_erase U _ huU).symm
        _ = ((indepNumOn G (U.filter (G.Adj u)) - 1 : ℕ) : ℤ) +
              ∑ c : H.ConnectedComponent,
                ∑ v ∈ compFinset c, ((indepNumOn G (U.filter (G.Adj v)) - 1 : ℕ) : ℤ) := by
            congr 1
            rw [← Finset.sum_biUnion hdisj, ← hpart_U']
    have hsum_all := Finset.sum_le_sum (s := Finset.univ)
      fun (c : H.ConnectedComponent) _ => hcomp_bound c
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      at hsum_all
    have hI_sum_z : (∑ c : H.ConnectedComponent, ((I ∩ compFinset c).card : ℤ)) = (I.card : ℤ) := by
      have := congrArg (Nat.cast (R := ℤ)) hI_sum
      simpa using this
    rw [hI_sum_z] at hsum_all
    have hr_pos : 1 ≤ Fintype.card H.ConnectedComponent := by
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < I.card)
      exact Fintype.card_pos_iff.mpr ⟨H.connectedComponentMk ⟨x, hIU' hx⟩⟩
    have hu_z : (Fintype.card H.ConnectedComponent : ℤ) - 1 ≤
        ((indepNumOn G (U.filter (G.Adj u)) - 1 : ℕ) : ℤ) := by omega
    have hfinal_z : (I.card : ℤ) - 1 ≤
        ∑ v ∈ U, ((indepNumOn G (U.filter (G.Adj v)) - 1 : ℕ) : ℤ) := by
      linarith
    have hfinal_cast : ((I.card - 1 : ℕ) : ℤ) ≤
        ((∑ v ∈ U, (indepNumOn G (U.filter (G.Adj v)) - 1) : ℕ) : ℤ) := by
      push_cast
      omega
    exact Int.ofNat_le.mp hfinal_cast

/-- **Local Independence Sum Lemma**: in a finite connected graph on at least two vertices,
`G.indepNum - 1 ≤ ∑ v, (indepNeighborsCard G v - 1)`. -/
theorem indepNum_sub_one_le_sum_indepNeighborsCard_sub_one (G : SimpleGraph α)
    [DecidableRel G.Adj] (h : G.Connected) (hn : 1 < Fintype.card α) :
    G.indepNum - 1 ≤ ∑ v : α, (indepNeighborsCard G v - 1) := by
  classical
  -- Obtain a maximum independent set `I`.
  have hmem : G.indepNum ∈ {n | ∃ s : Finset α, G.IsNIndepSet n s} := by
    apply Nat.sSup_mem
    · exact ⟨0, ∅, ⟨by simp [SimpleGraph.IsIndepSet], rfl⟩⟩
    · exact ⟨Fintype.card α, fun n ⟨s, hs⟩ => hs.card_eq ▸ s.card_le_univ⟩
  rcases hmem with ⟨I, hI_ind, hI_card⟩
  have hUconn : (G.induce ((Finset.univ : Finset α) : Set α)).Connected := by
    have : Nonempty ((Finset.univ : Finset α) : Set α) := by
      have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
      exact ⟨⟨Classical.arbitrary α, Finset.mem_univ _⟩⟩
    refine ⟨fun a b => ?_⟩
    obtain ⟨w⟩ := h.preconnected a.1 b.1
    let f : G →g G.induce ((Finset.univ : Finset α) : Set α) :=
      ⟨fun v => ⟨v, Finset.mem_univ v⟩, fun h => h⟩
    exact ⟨w.map f⟩
  have hmain := card_sub_one_le_sum_indepNumOn_sub_one G (Fintype.card α) Finset.univ
    Finset.card_univ hUconn (by rw [Finset.card_univ]; omega) I (Finset.subset_univ I) hI_ind
  rw [hI_card] at hmain
  refine hmain.trans (Finset.sum_le_sum fun v _ => ?_)
  exact Nat.sub_le_sub_right (indepNumOn_filter_adj_le_indepNeighborsCard G Finset.univ v) 1

/-- Double-counting lower bound on `∑ v, (indepNeighborsCard G v - 1)` in terms of the number
of vertices outside the complement-neighbourhood `NS` of minimum-degree vertices `S`. -/
theorem indepNum_mul_non_compl_adj_le_sum_indepNeighborsCard_sub_one (G : SimpleGraph α)
    [DecidableRel G.Adj] [Nonempty α] :
    let S := Finset.univ.filter fun v => Gᶜ.degree v = Gᶜ.maxDegree
    let NS := Finset.univ.filter fun w => ∃ v ∈ S, Gᶜ.Adj v w
    let t := Fintype.card α - NS.card
    (G.indepNum : ℤ) * ((t : ℤ) + 1) - (Fintype.card α : ℤ) - 1 ≤
      ∑ v : α, ((indepNeighborsCard G v - 1 : ℕ) : ℤ) := by
  classical
  intro S NS t
  -- Obtain a maximum independent set `I`.
  have hmem : G.indepNum ∈ {n | ∃ s : Finset α, G.IsNIndepSet n s} := by
    apply Nat.sSup_mem
    · exact ⟨0, ∅, ⟨by simp [SimpleGraph.IsIndepSet], rfl⟩⟩
    · exact ⟨Fintype.card α, fun n ⟨s, hs⟩ => hs.card_eq ▸ s.card_le_univ⟩
  rcases hmem with ⟨I, hI_ind, hI_card⟩
  -- Every vertex outside `I` has at least one neighbour in `I` (maximality).
  have hdom : ∀ w ∉ I, 1 ≤ (I.filter (G.Adj w)).card := by
    intro w hw
    by_contra h0
    have hempty : I.filter (G.Adj w) = ∅ := Finset.card_eq_zero.mp (by omega)
    have hins : G.IsIndepSet ((insert w I : Finset α) : Set α) := by
      intro x hx y hy hxy hadj
      simp only [Finset.coe_insert, Set.mem_insert_iff] at hx hy
      rcases hx with rfl | hxI <;> rcases hy with rfl | hyI
      · exact hxy rfl
      · have : y ∈ I.filter (G.Adj x) := Finset.mem_filter.mpr ⟨hyI, hadj⟩
        simp [hempty] at this
      · have : x ∈ I.filter (G.Adj y) := Finset.mem_filter.mpr ⟨hxI, hadj.symm⟩
        simp [hempty] at this
      · exact hI_ind hxI hyI hxy hadj
    have hle : (insert w I).card ≤ G.indepNum := by
      apply le_csSup
      · exact ⟨Fintype.card α, fun n ⟨s, hs⟩ => hs.card_eq ▸ s.card_le_univ⟩
      · exact ⟨insert w I, hins, rfl⟩
    rw [Finset.card_insert_of_notMem hw, hI_card] at hle
    omega
  -- Complement degree identity: `Gᶜ.degree v + G.degree v + 1 = Fintype.card α`.
  have hdeg_compl : ∀ v : α, Gᶜ.degree v + G.degree v + 1 = Fintype.card α := by
    intro v
    have hdisj : Disjoint (Gᶜ.neighborFinset v) (insert v (G.neighborFinset v)) := by
      rw [Finset.disjoint_right]
      intro w hw
      simp only [Finset.mem_insert, mem_neighborFinset, compl_adj, not_and, not_not] at hw ⊢
      rcases hw with rfl | hadj
      · exact fun hne => absurd rfl hne
      · exact fun _ => hadj
    have hunion : Gᶜ.neighborFinset v ∪ insert v (G.neighborFinset v) = Finset.univ := by
      ext w
      simp only [Finset.mem_union, Finset.mem_insert, mem_neighborFinset, compl_adj,
        Finset.mem_univ, iff_true]
      by_cases hvw : v = w
      · exact Or.inr (Or.inl hvw.symm)
      · by_cases hadj : G.Adj v w
        · exact Or.inr (Or.inr hadj)
        · exact Or.inl ⟨hvw, hadj⟩
    have hcard := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_insert_of_notMem (by simp),
      Finset.card_univ, card_neighborFinset_eq_degree, card_neighborFinset_eq_degree] at hcard
    omega
  -- `S` is nonempty and characterizes minimum-degree vertices of `G`.
  have hS_nonempty : S.Nonempty := by
    obtain ⟨v, hv⟩ := Gᶜ.exists_maximal_degree_vertex
    exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv.symm⟩⟩
  have hS_min : ∀ s ∈ S, ∀ v : α, G.degree s ≤ G.degree v := by
    intro s hs v
    have hds : Gᶜ.degree s = Gᶜ.maxDegree := (Finset.mem_filter.mp hs).2
    have hdv : Gᶜ.degree v ≤ Gᶜ.maxDegree := Gᶜ.degree_le_maxDegree v
    have h1 := hdeg_compl s
    have h2 := hdeg_compl v
    omega
  have hnotS_gt : ∀ s ∈ S, ∀ v ∉ S, G.degree s + 1 ≤ G.degree v := by
    intro s hs v hv
    have hds : Gᶜ.degree s = Gᶜ.maxDegree := (Finset.mem_filter.mp hs).2
    have hdv_le : Gᶜ.degree v ≤ Gᶜ.maxDegree := Gᶜ.degree_le_maxDegree v
    have hdv_ne : Gᶜ.degree v ≠ Gᶜ.maxDegree := fun heq =>
      hv (Finset.mem_filter.mpr ⟨Finset.mem_univ v, heq⟩)
    have h1 := hdeg_compl s
    have h2 := hdeg_compl v
    omega
  -- `t = (Finset.univ \ NS).card` is bounded by `G.degree s + 1`, and by `G.degree s` if two
  -- non-adjacent vertices lie in `S`.
  have ht_eq : t = (Finset.univ \ NS).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ NS), Finset.card_univ]
  have ht_le_succ : ∀ s ∈ S, t ≤ G.degree s + 1 := by
    intro s hs
    rw [ht_eq]
    have hsub : Finset.univ \ NS ⊆ insert s (G.neighborFinset s) := by
      intro w hw
      have hwNS : w ∉ NS := (Finset.mem_sdiff.mp hw).2
      simp only [Finset.mem_insert, mem_neighborFinset]
      by_cases hsw : s = w
      · exact Or.inl hsw.symm
      · right
        by_contra hna
        exact hwNS (Finset.mem_filter.mpr ⟨Finset.mem_univ w, s, hs, hsw, hna⟩)
    calc (Finset.univ \ NS).card
        ≤ (insert s (G.neighborFinset s)).card := Finset.card_le_card hsub
      _ = G.degree s + 1 := by
        rw [Finset.card_insert_of_notMem (by simp), card_neighborFinset_eq_degree]
  have ht_le_of_nonadj : ∀ s₁ ∈ S, ∀ s₂ ∈ S, s₁ ≠ s₂ → ¬G.Adj s₁ s₂ → t ≤ G.degree s₁ := by
    intro s₁ hs₁ s₂ hs₂ hne hna
    rw [ht_eq]
    have hsub : Finset.univ \ NS ⊆ G.neighborFinset s₁ := by
      intro w hw
      have hwNS : w ∉ NS := (Finset.mem_sdiff.mp hw).2
      rw [mem_neighborFinset]
      by_cases hsw : s₁ = w
      · subst hsw
        exact absurd (Finset.mem_filter.mpr
          ⟨Finset.mem_univ s₁, s₂, hs₂, hne.symm, fun hadj => hna hadj.symm⟩) hwNS
      · by_contra hna'
        exact hwNS (Finset.mem_filter.mpr ⟨Finset.mem_univ w, s₁, hs₁, hsw, hna'⟩)
    calc (Finset.univ \ NS).card
        ≤ (G.neighborFinset s₁).card := Finset.card_le_card hsub
      _ = G.degree s₁ := card_neighborFinset_eq_degree G s₁
  -- 3-way split on `(S ∩ I).card` gives `I.card * t ≤ (∑ v ∈ I, G.degree v) + 1`.
  have hdeg_sum_lb : I.card * t ≤ (∑ v ∈ I, G.degree v) + 1 := by
    by_cases h0 : (S ∩ I).card = 0
    · obtain ⟨s, hs⟩ := hS_nonempty
      have h1 : ∀ v ∈ I, t ≤ G.degree v := fun v hv => by
        have hvS : v ∉ S := fun hvS => by
          have : v ∈ S ∩ I := Finset.mem_inter.mpr ⟨hvS, hv⟩
          exact absurd (Finset.card_pos.mpr ⟨v, this⟩) (by omega)
        exact (ht_le_succ s hs).trans (hnotS_gt s hs v hvS)
      calc I.card * t = ∑ _ ∈ I, t := by simp
        _ ≤ ∑ v ∈ I, G.degree v := Finset.sum_le_sum h1
        _ ≤ (∑ v ∈ I, G.degree v) + 1 := Nat.le_succ _
    · by_cases h1 : (S ∩ I).card = 1
      · obtain ⟨v₀, hv₀_eq⟩ := Finset.card_eq_one.mp h1
        have hv₀_mem : v₀ ∈ S ∩ I := hv₀_eq ▸ Finset.mem_singleton_self v₀
        have hv₀S : v₀ ∈ S := (Finset.mem_inter.mp hv₀_mem).1
        have hv₀I : v₀ ∈ I := (Finset.mem_inter.mp hv₀_mem).2
        have hrest : ∀ v ∈ I.erase v₀, t ≤ G.degree v := fun v hv => by
          have hvne : v ≠ v₀ := (Finset.mem_erase.mp hv).1
          have hvI : v ∈ I := (Finset.mem_erase.mp hv).2
          have hvS : v ∉ S := fun hvS => by
            have : v ∈ S ∩ I := Finset.mem_inter.mpr ⟨hvS, hvI⟩
            rw [hv₀_eq, Finset.mem_singleton] at this
            exact hvne this
          exact (ht_le_succ v₀ hv₀S).trans (hnotS_gt v₀ hv₀S v hvS)
        have hsum_er : (I.erase v₀).card * t ≤ ∑ v ∈ I.erase v₀, G.degree v := by
          calc (I.erase v₀).card * t = ∑ _ ∈ I.erase v₀, t := by simp
            _ ≤ ∑ v ∈ I.erase v₀, G.degree v := Finset.sum_le_sum hrest
        have hv₀_le : t ≤ G.degree v₀ + 1 := ht_le_succ v₀ hv₀S
        have hsplit := Finset.add_sum_erase I (fun v => G.degree v) hv₀I
        have hcard_er : (I.erase v₀).card + 1 = I.card := by
          rw [Finset.card_erase_of_mem hv₀I]
          have := Finset.card_pos.mpr ⟨v₀, hv₀I⟩
          omega
        nlinarith
      · have h2 : 1 < (S ∩ I).card := by omega
        obtain ⟨v₁, hv₁, v₂, hv₂, hne⟩ := Finset.one_lt_card.mp h2
        have hv₁S : v₁ ∈ S := (Finset.mem_inter.mp hv₁).1
        have hv₁I : v₁ ∈ I := (Finset.mem_inter.mp hv₁).2
        have hv₂S : v₂ ∈ S := (Finset.mem_inter.mp hv₂).1
        have hv₂I : v₂ ∈ I := (Finset.mem_inter.mp hv₂).2
        have ht_le : t ≤ G.degree v₁ :=
          ht_le_of_nonadj v₁ hv₁S v₂ hv₂S hne (hI_ind hv₁I hv₂I hne)
        calc I.card * t = ∑ _ ∈ I, t := by simp
          _ ≤ ∑ v ∈ I, G.degree v :=
            Finset.sum_le_sum fun v _ => ht_le.trans (hS_min v₁ hv₁S v)
          _ ≤ (∑ v ∈ I, G.degree v) + 1 := Nat.le_succ _
  -- Double counting edges between `I` and `univ \ I`.
  have hdc : ∑ w ∈ Finset.univ \ I, (I.filter (G.Adj w)).card = ∑ v ∈ I, G.degree v := by
    trans ∑ w ∈ Finset.univ \ I, ∑ v ∈ I, if G.Adj w v then 1 else 0
    · exact Finset.sum_congr rfl fun w _ => Finset.card_filter _ _
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [← card_neighborFinset_eq_degree]
    have hsub : G.neighborFinset v ⊆ Finset.univ \ I := by
      intro w hw
      rw [mem_neighborFinset] at hw
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, fun hwI => ?_⟩
      exact hI_ind hv hwI hw.ne hw
    have hfilt : (Finset.univ \ I).filter (fun w => G.Adj w v) = G.neighborFinset v := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
        mem_neighborFinset]
      exact ⟨fun ⟨_, hadj⟩ => hadj.symm, fun hadj =>
        ⟨(Finset.mem_sdiff.mp (hsub ((mem_neighborFinset G v w).mpr hadj))).2, hadj.symm⟩⟩
    rw [← Finset.card_filter, hfilt]
  -- Lower bound `∑ v, (indepNeighborsCard G v - 1)` by restricting to `univ \ I`.
  have hsum_ge : ∑ w ∈ Finset.univ \ I, ((I.filter (G.Adj w)).card - 1) ≤
      ∑ v : α, (indepNeighborsCard G v - 1) := by
    calc ∑ w ∈ Finset.univ \ I, ((I.filter (G.Adj w)).card - 1)
        ≤ ∑ w ∈ Finset.univ \ I, (indepNeighborsCard G w - 1) := by
          refine Finset.sum_le_sum fun w _ => Nat.sub_le_sub_right ?_ 1
          exact card_le_indepNeighborsCard G
            (hI_ind.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))
            fun x hx => (Finset.mem_filter.mp hx).2
      _ ≤ ∑ v : α, (indepNeighborsCard G v - 1) :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  -- Convert `∑ w ∈ univ \ I, ((I.filter (G.Adj w)).card - 1)` to `ℤ`.
  have hsub_z : (∑ w ∈ Finset.univ \ I, (((I.filter (G.Adj w)).card - 1 : ℕ) : ℤ)) =
      (∑ v ∈ I, (G.degree v : ℤ)) - ((Fintype.card α : ℤ) - (I.card : ℤ)) := by
    have hterm : ∀ w ∈ Finset.univ \ I,
        (((I.filter (G.Adj w)).card - 1 : ℕ) : ℤ) =
          ((I.filter (G.Adj w)).card : ℤ) - 1 := by
      intro w hw
      have h1 := hdom w (Finset.mem_sdiff.mp hw).2
      omega
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      mul_one]
    have hdc_z : (∑ w ∈ Finset.univ \ I, ((I.filter (G.Adj w)).card : ℤ)) =
        ∑ v ∈ I, (G.degree v : ℤ) := by
      rw [← Nat.cast_sum, ← Nat.cast_sum, hdc]
    have hcard_sdiff : ((Finset.univ \ I).card : ℤ) = (Fintype.card α : ℤ) - (I.card : ℤ) := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ]
      have hle : I.card ≤ Fintype.card α := I.card_le_univ
      omega
    rw [hdc_z, hcard_sdiff]
  have hsum_ge_z : (∑ w ∈ Finset.univ \ I, (((I.filter (G.Adj w)).card - 1 : ℕ) : ℤ)) ≤
      ∑ v : α, ((indepNeighborsCard G v - 1 : ℕ) : ℤ) := by
    rw [← Nat.cast_sum, ← Nat.cast_sum]
    exact Nat.cast_le.mpr hsum_ge
  have hdeg_z : (I.card : ℤ) * (t : ℤ) ≤ (∑ v ∈ I, (G.degree v : ℤ)) + 1 := by
    rw [← Nat.cast_mul, ← Nat.cast_sum, ← Nat.cast_one, ← Nat.cast_add]
    exact Nat.cast_le.mpr hdeg_sum_lb
  rw [← hI_card]
  linarith

/-- For a connected graph on at least two vertices, `averageIndepNeighbors G - 1` equals the
average of `indepNeighborsCard G v - 1`. -/
lemma averageIndepNeighbors_sub_one_eq (G : SimpleGraph α) (h : G.Connected)
    (hn : 1 < Fintype.card α) :
    averageIndepNeighbors G - 1 =
      ((∑ v : α, (indepNeighborsCard G v - 1) : ℕ) : ℝ) / (Fintype.card α : ℝ) := by
  have hsum : (∑ v : α, indepNeighbors G v) =
      ((∑ v : α, (indepNeighborsCard G v - 1) : ℕ) : ℝ) + (Fintype.card α : ℝ) := by
    have hterm : ∀ v : α, indepNeighbors G v = ((indepNeighborsCard G v - 1 : ℕ) : ℝ) + 1 := by
      intro v
      have h1 := one_le_indepNeighborsCard_of_connected G h hn v
      unfold indepNeighbors
      rw [Nat.cast_sub h1, Nat.cast_one, sub_add_cancel]
    simp only [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one, Nat.cast_sum]
  have hnpos : (Fintype.card α : ℝ) ≠ 0 := by
    exact_mod_cast (by omega : Fintype.card α ≠ 0)
  unfold averageIndepNeighbors
  rw [hsum, add_div, div_self hnpos, add_sub_cancel_right]

/-- If `G.indepNum ≥ 2`, then the complement-neighbourhood of the minimum-degree vertices of `G`
is nonempty. -/
lemma one_le_card_compl_neighbor_of_two_le_indepNum (G : SimpleGraph α) [DecidableRel G.Adj]
    [Nonempty α] (ha : 2 ≤ G.indepNum) :
    let S := Finset.univ.filter fun v => Gᶜ.degree v = Gᶜ.maxDegree
    let NS := Finset.univ.filter fun w => ∃ v ∈ S, Gᶜ.Adj v w
    1 ≤ NS.card := by
  intro S NS
  by_contra h0
  have hNS0 : NS = ∅ := Finset.card_eq_zero.mp (by omega)
  obtain ⟨s, hs⟩ := Gᶜ.exists_maximal_degree_vertex
  have hsS : s ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs.symm⟩
  have hmax0 : Gᶜ.maxDegree = 0 := by
    by_contra hm
    obtain ⟨w, hw⟩ := Finset.card_pos.mp
      (by rw [card_neighborFinset_eq_degree]; omega : 0 < (Gᶜ.neighborFinset s).card)
    have : w ∈ NS := Finset.mem_filter.mpr
      ⟨Finset.mem_univ w, s, hsS, (mem_neighborFinset Gᶜ s w).mp hw⟩
    simp [hNS0] at this
  have hall : ∀ u v : α, u ≠ v → G.Adj u v := fun u v huv => by
    by_contra hna
    have h1 : 1 ≤ Gᶜ.degree u := by
      rw [← card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨v, (mem_neighborFinset Gᶜ u v).mpr ⟨huv, hna⟩⟩
    have := Gᶜ.degree_le_maxDegree u
    omega
  have hle1 : G.indepNum ≤ 1 := csSup_le ⟨0, ∅, ⟨by simp [SimpleGraph.IsIndepSet], rfl⟩⟩
    fun _ ⟨s, hs⟩ => hs.card_eq ▸ Finset.card_le_one.mpr fun x hx y hy =>
      by_contra fun hxy => hs.isIndepSet hx hy hxy (hall x y hxy)
  omega

end SimpleGraph
