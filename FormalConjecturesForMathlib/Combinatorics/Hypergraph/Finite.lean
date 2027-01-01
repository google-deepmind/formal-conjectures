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

public import FormalConjecturesForMathlib.Combinatorics.Hypergraph.Basic
public import Mathlib.Combinatorics.SetFamily.Intersecting
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.ENat.Lattice
public import FormalConjecturesForMathlib.Combinatorics.SetFamily.PropertyB
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Order.MonotoneConvergence

@[expose] public section

/-!
# Finite hypergraphs and block designs

Finite hypergraphs are finite families of finite vertex sets. This file supplies uniformity,
weak vertex coloring, independent sets, transversals, designs, and finite extremal counts.
`Finset.toHypergraph` connects this presentation to Mathlib's `Hypergraph`.

The ground type includes isolated vertices. The support is `H.biUnion id` when only incident
vertices should be counted. Colorings require two differently colored vertices in every edge;
empty and singleton edges therefore admit no proper coloring.
-/

namespace Set

/-- A family of finite sets has a transversal with at most `k` vertices. -/
def HasFiniteTransversal {V : Type*} (F : Set (Finset V)) (k : ℕ) : Prop :=
  ∃ S : Finset V, S.card ≤ k ∧ ∀ e ∈ F, ∃ v ∈ S, v ∈ e

end Set

namespace Finset

variable {V : Type*} [DecidableEq V]

/-- Every edge has exactly `r` vertices. -/
def IsUniform (H : Finset (Finset V)) (r : ℕ) : Prop := ∀ e ∈ H, e.card = r

/-- The hypergraph with edge family `H` and ground vertex set `S`. -/
def toHypergraph (H : Finset (Finset V)) (S : Finset V) (h : ∀ e ∈ H, e ⊆ S) :
    Hypergraph V :=
  Hypergraph.ofEdgeFamily (H : Set (Finset V)) S h

omit [DecidableEq V] in
/-- Conversion preserves uniformity. -/
@[simp]
theorem isUniform_toHypergraph_iff (H : Finset (Finset V)) (S : Finset V)
    (h : ∀ e ∈ H, e ⊆ S) (r : ℕ) :
    (H.toHypergraph S h).IsUniform r ↔ H.IsUniform r := by
  exact Hypergraph.isUniform_ofEdgeFamily_iff

/-- A weak proper coloring has no monochromatic edge. -/
def IsProperHypergraphColoring (H : Finset (Finset V)) {C : Type*} (c : V → C) : Prop :=
  ∀ e ∈ H, ∃ x ∈ e, ∃ y ∈ e, c x ≠ c y

omit [DecidableEq V] in
/-- Conversion preserves weak proper colorings. -/
@[simp]
theorem isProperColoring_toHypergraph_iff {C : Type*} (H : Finset (Finset V))
    (S : Finset V) (h : ∀ e ∈ H, e ⊆ S) (f : V → C) :
    (H.toHypergraph S h).IsProperColoring f ↔ H.IsProperHypergraphColoring f := by
  exact Hypergraph.isProperColoring_ofEdgeFamily_iff

/-- The edge family admits a weak proper coloring with `k` colors. -/
def HypergraphColorable (H : Finset (Finset V)) (k : ℕ) : Prop :=
  ∃ c : V → Fin k, H.IsProperHypergraphColoring c

omit [DecidableEq V] in
/-- Two-colorability agrees with the existing Property B predicate. -/
theorem hypergraphColorable_two_iff (H : Finset (Finset V)) :
    H.HypergraphColorable 2 ↔ H.HasPropertyB := Iff.rfl

/-- The weak chromatic number is exactly `k`. -/
def HasHypergraphChromaticNumber (H : Finset (Finset V)) (k : ℕ) : Prop :=
  H.HypergraphColorable k ∧ ∀ j < k, ¬ H.HypergraphColorable j

/-- No edge is contained in this set of vertices. -/
def IsHypergraphIndependent (H : Finset (Finset V)) (S : Finset V) : Prop :=
  ∀ e ∈ H, ¬ e ⊆ S

/-- The number of hyperedges containing a vertex. -/
def hypergraphDegree (H : Finset (Finset V)) (v : V) : ℕ := #{e ∈ H | v ∈ e}

/-- Distinct edges intersect in at most one vertex. -/
def IsLinearHypergraph (H : Finset (Finset V)) : Prop :=
  (H : Set (Finset V)).Pairwise fun e f ↦ (e ∩ f).card ≤ 1

/-- Some `m` vertices span at least `k` edges. -/
def ContainsSubgraph (H : Finset (Finset V)) (m k : ℕ) : Prop :=
  ∃ S : Finset V, S.card = m ∧ k ≤ #{e ∈ H | e ⊆ S}

/-- The edges induced on a vertex set. -/
def hypergraphInduce (H : Finset (Finset V)) (S : Finset V) : Finset (Finset V) :=
  H.filter (· ⊆ S)

/-- A copy of the complete `r`-uniform hypergraph on `k` vertices. -/
def ContainsCompleteHypergraph (H : Finset (Finset V)) (r k : ℕ) : Prop :=
  ∃ S : Finset V, S.card = k ∧ S.powersetCard r ⊆ H

/-- A collection of `k` pairwise vertex-disjoint edges. -/
def HasHypergraphMatching (H : Finset (Finset V)) (k : ℕ) : Prop :=
  ∃ M ⊆ H, M.card = k ∧ (M : Set (Finset V)).Pairwise Disjoint

/-- Every `t`-set of ground vertices lies in exactly one block. -/
def IsBlockDesign (H : Finset (Finset V)) (t k : ℕ) : Prop :=
  H.IsUniform k ∧ ∀ S : Finset V, S.card = t → ∃! e, e ∈ H ∧ S ⊆ e

/-- A pairwise balanced design, permitting a block equal to the ground set. -/
def IsPairwiseBalancedDesign (H : Finset (Finset V)) : Prop :=
  (∀ e ∈ H, 2 ≤ e.card) ∧
    ∀ S : Finset V, S.card = 2 → ∃! e, e ∈ H ∧ S ⊆ e

/-- The nondecreasing block-size sequence, retaining repeated sizes. -/
def blockSizeProfile (H : Finset (Finset V)) : List ℕ :=
  (H.val.map Finset.card).sort (· ≤ ·)

/-- Partition into complete `r`-graphs with either `r` or `r+1` vertices. -/
def IsCompleteHypergraphDecomposition (H : Finset (Finset V)) (r : ℕ)
    (D : Finset (Finset V)) : Prop :=
  (∀ S ∈ D, S.card = r ∨ S.card = r + 1) ∧
    H = D.biUnion (fun S ↦ S.powersetCard r) ∧
    (D : Set (Finset V)).Pairwise fun S T ↦ Disjoint (S.powersetCard r) (T.powersetCard r)

/-- A complete `t`-partite `t`-uniform hypergraph with `r` vertices in each part. -/
def ContainsCompletePartiteHypergraph (H : Finset (Finset V)) (t r : ℕ) : Prop :=
  ∃ f : Fin t × Fin r ↪ V, ∀ a : Fin t → Fin r,
    (Finset.univ.image fun i ↦ f (i, a i)) ∈ H

/-- Two distinct disjoint pairs of edges with the same union. -/
def HasRepeatedDisjointUnion (H : Finset (Finset V)) : Prop :=
  ∃ A ∈ H, ∃ B ∈ H, ∃ C ∈ H, ∃ D ∈ H,
    Disjoint A B ∧ Disjoint C D ∧ A ∪ B = C ∪ D ∧
    A ≠ B ∧ C ≠ D ∧ A ≠ C ∧ A ≠ D ∧ B ≠ C ∧ B ≠ D

omit [DecidableEq V] in
@[simp] theorem isUniform_empty (r : ℕ) : (∅ : Finset (Finset V)).IsUniform r := by
  simp [IsUniform]

/-- The cardinal bound in `ContainsSubgraph` counts edges, not copies with labels. -/
theorem containsSubgraph_iff (H : Finset (Finset V)) (m k : ℕ) :
    H.ContainsSubgraph m k ↔ ∃ S : Finset V,
      S.card = m ∧ k ≤ (H.hypergraphInduce S).card := Iff.rfl

omit [DecidableEq V] in
/-- A singleton edge prevents any weak proper coloring. -/
theorem not_colorable_singleton (v : V) (k : ℕ) :
    ¬ ({ {v} } : Finset (Finset V)).HypergraphColorable k := by
  rintro ⟨c, hc⟩
  simp [IsProperHypergraphColoring] at hc

open scoped Classical in
/-- The largest cardinality of an independent vertex set in a finite ground type. -/
noncomputable def hypergraphIndependenceNumber [Fintype V] (H : Finset (Finset V)) : ℕ :=
  ((Finset.univ : Finset V).powerset.filter H.IsHypergraphIndependent).sup Finset.card

open scoped Classical in
/-- Subsets of the incident vertices witnessing Property B. -/
noncomputable def propertyBWitnesses (H : Finset (Finset V)) : Finset (Finset V) :=
  (H.biUnion id).powerset.filter fun B ↦
    (∀ e ∈ H, (e ∩ B).Nonempty) ∧ H.IsHypergraphIndependent B

end Finset

namespace Hypergraph

open scoped Classical in
/-- Maximum number of edges among `r`-uniform families satisfying `P` on `n` labeled vertices.
The value is zero if no family is admissible. -/
noncomputable def extremalNumber (n r : ℕ) (P : Finset (Finset (Fin n)) → Prop) : ℕ :=
  (((Finset.univ : Finset (Fin n)).powersetCard r).powerset.filter P).sup Finset.card

/-- The extremal number forbidding a complete uniform hypergraph. -/
noncomputable def cliqueExtremalNumber (n r k : ℕ) : ℕ :=
  extremalNumber n r fun H ↦ ¬ H.ContainsCompleteHypergraph r k

/-- The extremal number forbidding `e` edges on `v` vertices (not necessarily induced). -/
noncomputable def configurationExtremalNumber (n r v e : ℕ) : ℕ :=
  extremalNumber n r fun H ↦ ¬ H.ContainsSubgraph v e

/-- The extremal number forbidding a complete balanced multipartite uniform hypergraph. -/
noncomputable def partiteExtremalNumber (n t r : ℕ) : ℕ :=
  extremalNumber n t fun H ↦ ¬ H.ContainsCompletePartiteHypergraph t r

/-- Minimum edge count for chromatic number `k`, with infinity when no such graph exists. -/
noncomputable def minChromaticEdges (r k : ℕ) : ℕ∞ :=
  ⨅ (n : ℕ) (H : Finset (Finset (Fin n))) (_ : H.IsUniform r)
    (_ : H.HasHypergraphChromaticNumber k), (H.card : ℕ∞)

open scoped Classical in
/-- All block-size sequences of pairwise balanced designs on `n` labeled vertices. -/
noncomputable def blockSizeProfiles (n : ℕ) : Finset (List ℕ) :=
  (((Finset.univ : Finset (Fin n)).powerset.powerset).filter
    Finset.IsPairwiseBalancedDesign).image Finset.blockSizeProfile

/-- The normalized clique extremal numbers `ex_r(n, K_k^r) / n.choose r` converge to a
limit in `[0, 1]` by the Katona–Nemetz–Simonovits averaging inequality. -/
theorem exists_tendsto_cliqueExtremalNumber_div_choose (r k : ℕ) :
    ∃ π ∈ Set.Icc (0 : ℝ) 1,
      Filter.Tendsto (fun n : ℕ ↦ (cliqueExtremalNumber n r k : ℝ) / n.choose r)
        Filter.atTop (nhds π) := by
  -- averaging over deleted vertices: `(n + 1 - r) ex(n + 1) ≤ (n + 1) ex(n)`
  have step : ∀ n, (n + 1 - r) * cliqueExtremalNumber (n + 1) r k ≤
      (n + 1) * cliqueExtremalNumber n r k := by
    intro n
    classical
    -- every admissible family on `n + 1` vertices satisfies the averaging bound
    have key : ∀ H : Finset (Finset (Fin (n + 1))),
        H ⊆ (Finset.univ : Finset (Fin (n + 1))).powersetCard r →
        ¬ H.ContainsCompleteHypergraph r k →
        (n + 1 - r) * H.card ≤ (n + 1) * cliqueExtremalNumber n r k := by
      intro H hHsub hHfree
      -- deleting a vertex `v` leaves an admissible family on `n` vertices
      have hdel : ∀ v : Fin (n + 1),
          (H.filter fun e ↦ v ∉ e).card ≤ cliqueExtremalNumber n r k := by
        intro v
        set G : Finset (Finset (Fin n)) := ((Finset.univ : Finset (Fin n)).powersetCard r).filter
          fun f ↦ f.map v.succAboveEmb ∈ H with hG
        rw [cliqueExtremalNumber, extremalNumber]
        refine le_trans ?_ (Finset.le_sup (f := Finset.card) (b := G) ?_)
        swap
        · refine (@Finset.mem_filter _ _ (fun _ ↦ Classical.propDecidable _) _ _).2
            ⟨Finset.mem_powerset.2 (Finset.filter_subset _ _), ?_⟩
          rintro ⟨S, hS, hSG⟩
          refine hHfree ⟨S.map v.succAboveEmb, by rw [Finset.card_map, hS], ?_⟩
          rw [Finset.powersetCard_map]
          intro e he
          rw [Finset.mem_map] at he
          obtain ⟨T, hT, rfl⟩ := he
          have := hSG hT
          rw [hG, Finset.mem_filter] at this
          exact this.2
        refine Finset.card_le_card_of_surjOn (fun f ↦ f.map v.succAboveEmb) ?_
        intro e he
        rw [Finset.mem_coe, Finset.mem_filter] at he
        obtain ⟨heH, hve⟩ := he
        have hmap : (Finset.univ.filter fun y ↦ v.succAbove y ∈ e).map v.succAboveEmb = e := by
          ext x
          simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
            Fin.coe_succAboveEmb]
          constructor
          · rintro ⟨y, hy, rfl⟩
            exact hy
          · intro hx
            obtain ⟨y, rfl⟩ := Fin.exists_succAbove_eq (fun h : x = v ↦ hve (h ▸ hx))
            exact ⟨y, hx, rfl⟩
        refine ⟨Finset.univ.filter fun y ↦ v.succAbove y ∈ e, ?_, hmap⟩
        rw [Finset.mem_coe, hG, Finset.mem_filter, hmap, Finset.mem_powersetCard]
        refine ⟨⟨Finset.subset_univ _, ?_⟩, heH⟩
        rw [← Finset.card_map v.succAboveEmb, hmap]
        exact (Finset.mem_powersetCard.1 (hHsub heH)).2
      -- double counting
      have hsum : ∑ v : Fin (n + 1), (H.filter fun e ↦ v ∉ e).card = (n + 1 - r) * H.card := by
        simp only [Finset.card_filter]
        rw [Finset.sum_comm]
        have : ∀ e ∈ H, (∑ v : Fin (n + 1), if v ∉ e then 1 else 0) = n + 1 - r := by
          intro e he
          rw [← Finset.card_filter, Finset.filter_not, Finset.filter_mem_eq_inter,
            Finset.univ_inter, ← Finset.compl_eq_univ_sdiff, Finset.card_compl, Fintype.card_fin,
            (Finset.mem_powersetCard.1 (hHsub he)).2]
        rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_comm]
      calc (n + 1 - r) * H.card = ∑ v : Fin (n + 1), (H.filter fun e ↦ v ∉ e).card := hsum.symm
        _ ≤ ∑ _v : Fin (n + 1), cliqueExtremalNumber n r k :=
            Finset.sum_le_sum fun v _ ↦ hdel v
        _ = (n + 1) * cliqueExtremalNumber n r k := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hgen : ∀ s : Finset (Finset (Finset (Fin (n + 1)))),
        (∀ H ∈ s, H ⊆ (Finset.univ : Finset (Fin (n + 1))).powersetCard r ∧
          ¬ H.ContainsCompleteHypergraph r k) →
        (n + 1 - r) * s.sup Finset.card ≤ (n + 1) * cliqueExtremalNumber n r k := by
      intro s hs
      rcases Finset.eq_empty_or_nonempty s with h | h
      · rw [h, Finset.sup_empty, bot_eq_zero, mul_zero]
        exact Nat.zero_le _
      · obtain ⟨H, hH, hsup⟩ := Finset.exists_mem_eq_sup _ h Finset.card
        rw [hsup]
        exact key H (hs H hH).1 (hs H hH).2
    rw [cliqueExtremalNumber, extremalNumber]
    refine hgen _ fun H hH ↦ ?_
    have hH' := (@Finset.mem_filter _ _ (fun _ ↦ Classical.propDecidable _) _ _).1 hH
    exact ⟨Finset.mem_powerset.1 hH'.1, hH'.2⟩
  set a : ℕ → ℝ := fun n ↦ (cliqueExtremalNumber n r k : ℝ) / n.choose r with ha
  -- the extremal number never exceeds the number of `r`-subsets
  have hle : ∀ n, cliqueExtremalNumber n r k ≤ n.choose r := by
    intro n
    rw [cliqueExtremalNumber, extremalNumber]
    refine Finset.sup_le fun H hH ↦ ?_
    have hH' := (@Finset.mem_filter _ _ (fun _ ↦ Classical.propDecidable _) _ _).1 hH
    calc H.card ≤ ((Finset.univ : Finset (Fin n)).powersetCard r).card :=
          Finset.card_le_card (Finset.mem_powerset.1 hH'.1)
      _ = n.choose r := by rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have ha01 : ∀ n, a n ∈ Set.Icc (0 : ℝ) 1 := fun n ↦
    ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
      div_le_one_of_le₀ (by exact_mod_cast hle n) (Nat.cast_nonneg _)⟩
  -- from dimension `r` on, the normalized extremal numbers are non-increasing
  have hstep : ∀ n, r ≤ n → a (n + 1) ≤ a n := by
    intro n hn
    have h1 := step n
    have h2 := Nat.choose_mul_succ_eq n r
    have hC0 : 0 < n.choose r := Nat.choose_pos hn
    have hC1 : 0 < (n + 1).choose r := Nat.choose_pos (by omega)
    have hnat : cliqueExtremalNumber (n + 1) r k * n.choose r ≤
        cliqueExtremalNumber n r k * (n + 1).choose r := by
      refine Nat.le_of_mul_le_mul_right ?_ (Nat.succ_pos n)
      calc cliqueExtremalNumber (n + 1) r k * n.choose r * (n + 1)
          = (n + 1 - r) * cliqueExtremalNumber (n + 1) r k * (n + 1).choose r := by
            rw [mul_assoc, h2]; ring
        _ ≤ (n + 1) * cliqueExtremalNumber n r k * (n + 1).choose r :=
            Nat.mul_le_mul_right _ h1
        _ = cliqueExtremalNumber n r k * (n + 1).choose r * (n + 1) := by ring
    simp only [ha]
    rw [div_le_div_iff₀ (by exact_mod_cast hC1) (by exact_mod_cast hC0)]
    exact_mod_cast hnat
  set b : ℕ → ℝ := fun m ↦ a (m + r) with hb
  have hanti : Antitone b := antitone_nat_of_succ_le fun m ↦ by
    simp only [hb]
    rw [show m + 1 + r = m + r + 1 by ring]
    exact hstep (m + r) (by omega)
  have hbdd : BddBelow (Set.range b) := ⟨0, by
    rintro _ ⟨m, rfl⟩
    exact (ha01 (m + r)).1⟩
  refine ⟨⨅ m, b m, ⟨le_ciInf fun m ↦ (ha01 (m + r)).1,
    (ciInf_le hbdd 0).trans (ha01 (0 + r)).2⟩, ?_⟩
  exact (Filter.tendsto_add_atTop_iff_nat r).1 (tendsto_atTop_ciInf hanti hbdd)


end Hypergraph
