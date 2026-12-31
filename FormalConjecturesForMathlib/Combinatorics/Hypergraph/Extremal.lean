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

public import FormalConjecturesForMathlib.Combinatorics.Hypergraph.Finite
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

/-!
# Extremal parameters for hypergraphs

Shared counting and local-to-global parameters for uniform hypergraphs, designs, transversals
and dense subgraphs. Finite extrema use all labeled edge families; isomorphic copies are not
counted separately when counting edges or block-size profiles.
-/

namespace Hypergraph

open Filter

/-- All `r`-uniform hypergraphs on `n` vertices with exactly `m` edges. -/
def fixedSizeFamilies (n r m : ℕ) : Finset (Finset (Finset (Fin n))) :=
  ((Finset.univ : Finset (Fin n)).powersetCard r).powersetCard m

open scoped Classical in
/-- Probability of a matching in a uniformly chosen fixed-size edge family.
This is the cardinality of the event divided by that of the finite sample space; it is zero
when `m` exceeds the number of possible edges. -/
noncomputable def matchingProbability (n r m k : ℕ) : ℝ :=
  ((fixedSizeFamilies n r m).filter (fun H ↦ H.HasHypergraphMatching k)).card /
    ((fixedSizeFamilies n r m).card : ℝ)

open scoped Classical in
/-- Smallest independence number of a linear three-uniform hypergraph on `n` vertices. -/
noncomputable def linearIndependenceNumber (n : ℕ) : ℕ :=
  n - ((((Finset.univ : Finset (Fin n)).powersetCard 3).powerset.filter
    Finset.IsLinearHypergraph).sup fun H ↦ n - H.hypergraphIndependenceNumber)

/-- Maximum global transversal size under a local vertex-set constraint.
Infinity records that no finite bound works. -/
noncomputable def localTransversalBound (r v a : ℕ) : ℕ∞ :=
  ⨅ (b : ℕ) (_ : ∀ (n : ℕ) (H : Finset (Finset (Fin n))), H.IsUniform r →
    (∀ S : Finset (Fin n), S.card ≤ v →
      (H.hypergraphInduce S : Set (Finset (Fin n))).HasFiniteTransversal a) →
    (H : Set (Finset (Fin n))).HasFiniteTransversal b), (b : ℕ∞)

/-- Global transversal bound for a uniform family whose small subfamilies have small
transversals. Subfamilies with fewer than `q` edges are included. -/
noncomputable def subfamilyTransversalBound (k q a : ℕ) : ℕ∞ :=
  ⨅ (b : ℕ) (_ : ∀ (V : Type) (F : Set (Finset V)),
    (∀ e ∈ F, e.card = k) →
    (∀ E : Finset (Finset V), (↑E : Set _) ⊆ F → E.card ≤ q →
      (E : Set (Finset V)).HasFiniteTransversal a) → F.HasFiniteTransversal b), (b : ℕ∞)

/-- A `k`-uniform family satisfying the `q`-subfamily `a`-transversal condition without any
transversal of size strictly less than `b` witnesses `b ≤ subfamilyTransversalBound k q a`. -/
theorem le_subfamilyTransversalBound_of_witness {k q a b : ℕ}
    (V : Type) (F : Set (Finset V))
    (hu : ∀ e ∈ F, e.card = k)
    (hl : ∀ E : Finset (Finset V), (↑E : Set _) ⊆ F → E.card ≤ q →
      (E : Set (Finset V)).HasFiniteTransversal a)
    (hno : ∀ b' < b, ¬ F.HasFiniteTransversal b') :
    (b : ℕ∞) ≤ subfamilyTransversalBound k q a := by
  refine le_iInf₂ fun b' hb' ↦ ?_
  by_contra hlt
  have hlt' : b' < b := by
    exact_mod_cast lt_of_not_ge hlt
  exact hno b' hlt' (hb' V F hu hl)

/-- Strengthening the local subfamily threshold from `q₁` to `q₂ ≥ q₁` shrinks the class of
admissible hypergraphs, so `subfamilyTransversalBound` is antitone in `q`. -/
theorem subfamilyTransversalBound_anti_q {k q₁ q₂ a : ℕ} (hq : q₁ ≤ q₂) :
    subfamilyTransversalBound k q₂ a ≤ subfamilyTransversalBound k q₁ a := by
  refine le_iInf₂ fun b hb ↦ iInf₂_le b fun V F hu hl ↦ ?_
  exact hb V F hu fun E hEF hEq ↦ hl E hEF (hEq.trans hq)

section MonotonicityInUniformity

private def inlEmb (V W : Type) : V ↪ V ⊕ W :=
  ⟨Sum.inl, Sum.inl_injective⟩

open scoped Classical in
private noncomputable def liftEdge {V : Type} {n : ℕ} (e : Finset V) (i : Fin n) :
    Finset (V ⊕ Fin n) :=
  insert (Sum.inr i : V ⊕ Fin n) (e.map (inlEmb V (Fin n)))

private noncomputable def projLeft {V : Type} {n : ℕ} (S : Finset (V ⊕ Fin n)) : Finset V :=
  S.preimage Sum.inl Sum.inl_injective.injOn

private theorem card_liftEdge {V : Type} {n : ℕ} (e : Finset V) (i : Fin n) :
    (liftEdge e i).card = e.card + 1 := by
  classical
  simp only [liftEdge]
  have hnot : (Sum.inr i : V ⊕ Fin n) ∉ e.map (inlEmb V (Fin n)) := by simp [inlEmb]
  rw [Finset.card_insert_of_notMem hnot, Finset.card_map]

private theorem projLeft_liftEdge {V : Type} {n : ℕ} (e : Finset V) (i : Fin n) :
    projLeft (liftEdge e i) = e := by
  classical
  ext v
  simp [projLeft, liftEdge, inlEmb]

private theorem card_projLeft_le {V : Type} {n : ℕ} (S : Finset (V ⊕ Fin n)) :
    (projLeft S).card ≤ S.card := by
  classical
  have hmap : (projLeft S).map (inlEmb V (Fin n)) ⊆ S := by
    intro x hx
    simp only [Finset.mem_map, projLeft, Finset.mem_preimage, inlEmb,
      Function.Embedding.coeFn_mk] at hx
    rcases hx with ⟨v, hv, rfl⟩
    exact hv
  simpa using Finset.card_le_card hmap

/-- One-step monotonicity of `subfamilyTransversalBound` in the uniformity `k`, proved by
adjoining `b + 1` auxiliary vertices on `V ⊕ Fin (b + 1)`. -/
theorem subfamilyTransversalBound_le_succ (k q a : ℕ) :
    subfamilyTransversalBound k q a ≤ subfamilyTransversalBound (k + 1) q a := by
  refine le_iInf₂ fun b hb ↦ iInf₂_le b fun V F hu hl ↦ ?_
  classical
  let F' : Set (Finset (V ⊕ Fin (b + 1))) :=
    {e' | ∃ e ∈ F, ∃ i : Fin (b + 1), e' = liftEdge e i}
  have hu' : ∀ e' ∈ F', e'.card = k + 1 := by
    rintro e' ⟨e, heF, i, rfl⟩
    rw [card_liftEdge, hu e heF]
  have hl' : ∀ E' : Finset (Finset (V ⊕ Fin (b + 1))),
      (↑E' : Set _) ⊆ F' → E'.card ≤ q →
      (E' : Set (Finset (V ⊕ Fin (b + 1)))).HasFiniteTransversal a := by
    intro E' hE'F' hE'q
    let E : Finset (Finset V) := E'.image projLeft
    have hEF : (↑E : Set (Finset V)) ⊆ F := by
      intro e he
      simp only [E, Finset.coe_image, Set.mem_image, Finset.mem_coe] at he
      rcases he with ⟨e', he'E', rfl⟩
      rcases hE'F' he'E' with ⟨e₀, he₀F, i, rfl⟩
      simpa [projLeft_liftEdge] using he₀F
    obtain ⟨S, hSa, hShit⟩ := hl E hEF (Finset.card_image_le.trans hE'q)
    refine ⟨S.map (inlEmb V (Fin (b + 1))), by simpa using hSa, fun e' he'E' ↦ ?_⟩
    obtain ⟨v, hvS, hvproj⟩ := hShit (projLeft e') (Finset.mem_image_of_mem projLeft he'E')
    exact ⟨Sum.inl v, Finset.mem_map_of_mem _ hvS, by simpa [projLeft] using hvproj⟩
  obtain ⟨T', hT'b, hT'hit⟩ := hb (V ⊕ Fin (b + 1)) F' hu' hl'
  let R : Finset (Fin (b + 1)) := T'.preimage Sum.inr Sum.inr_injective.injOn
  have hRcard : R.card < (Finset.univ : Finset (Fin (b + 1))).card := by
    have hRmap : R.map ⟨Sum.inr, Sum.inr_injective⟩ ⊆ T' := by
      intro x hx
      simp only [Finset.mem_map, R, Finset.mem_preimage, Function.Embedding.coeFn_mk] at hx
      rcases hx with ⟨i, hi, rfl⟩
      exact hi
    have hle : R.card ≤ T'.card := by simpa using Finset.card_le_card hRmap
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  have hne : ((Finset.univ : Finset (Fin (b + 1))) \ R).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
    exact (not_le_of_gt hRcard) (Finset.card_le_card hemp)
  obtain ⟨i₀, hi₀⟩ := hne
  have hi₀_not : (Sum.inr i₀ : V ⊕ Fin (b + 1)) ∉ T' := by
    simpa [R] using hi₀
  refine ⟨projLeft T', (card_projLeft_le T').trans hT'b, fun e heF ↦ ?_⟩
  obtain ⟨x, hxT', hxe'⟩ := hT'hit (liftEdge e i₀) ⟨e, heF, i₀, rfl⟩
  rcases x with v | j
  · refine ⟨v, by simpa [projLeft] using hxT', ?_⟩
    simpa [liftEdge, inlEmb] using hxe'
  · simp only [liftEdge, Finset.mem_insert, Sum.inr.injEq, Finset.mem_map, inlEmb,
      Function.Embedding.coeFn_mk, reduceCtorEq, and_false, exists_false, or_false] at hxe'
    subst hxe'
    exact (hi₀_not hxT').elim

/-- `subfamilyTransversalBound` is monotone in the uniformity `k`. -/
theorem subfamilyTransversalBound_mono_k {k₁ k₂ q a : ℕ} (hk : k₁ ≤ k₂) :
    subfamilyTransversalBound k₁ q a ≤ subfamilyTransversalBound k₂ q a := by
  induction hk with
  | refl => exact le_rfl
  | @step m _ ih => exact ih.trans (subfamilyTransversalBound_le_succ m q a)

end MonotonicityInUniformity

section SubfamilyTransversalBounds

/-- Greedy maximal-matching bound: when `a < q`, no `k`-uniform family whose subfamilies of at
most `q` edges admit `a`-transversals can contain `a + 1` pairwise disjoint edges, so it admits
a global transversal of size at most `a * k`. -/
theorem subfamilyTransversalBound_le_mul {k q a : ℕ} (haq : a < q) :
    subfamilyTransversalBound k q a ≤ ((a * k : ℕ) : ℕ∞) := by
  classical
  refine iInf_le_of_le (a * k) (iInf_le_of_le ?_ le_rfl)
  induction a generalizing q with
  | zero =>
    intro V F _ hl
    refine ⟨∅, by simp, fun e heF ↦ ?_⟩
    obtain ⟨S, hS0, hhit⟩ := hl {e} (by simpa using heF) (by simp; omega)
    obtain ⟨x, hxS, _⟩ := hhit e (Finset.mem_singleton_self e)
    rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hS0)] at hxS
    exact (Finset.notMem_empty x hxS).elim
  | succ a ih =>
    intro V F hu hl
    by_cases hF : F.Nonempty
    · obtain ⟨e₀, he₀⟩ := hF
      let F' : Set (Finset V) := {e ∈ F | Disjoint e₀ e}
      have hl' : ∀ E' : Finset (Finset V), (↑E' : Set _) ⊆ F' → E'.card ≤ q - 1 →
          (E' : Set (Finset V)).HasFiniteTransversal a := by
        intro E' hE' hcard
        have hsub : (↑(insert e₀ E') : Set (Finset V)) ⊆ F := by
          intro e he
          simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at he
          rcases he with rfl | he'
          · exact he₀
          · exact (hE' he').1
        have hcard' : (insert e₀ E').card ≤ q := (Finset.card_insert_le e₀ E').trans (by omega)
        obtain ⟨S, hSa, hhit⟩ := hl (insert e₀ E') hsub hcard'
        obtain ⟨x₀, hx₀S, hx₀e₀⟩ := hhit e₀ (Finset.mem_insert_self e₀ E')
        have herase : (S.erase x₀).card ≤ a := by
          have := Finset.card_erase_lt_of_mem hx₀S
          omega
        refine ⟨S.erase x₀, herase, fun e heE' ↦ ?_⟩
        obtain ⟨x, hxS, hxe⟩ := hhit e (Finset.mem_insert_of_mem heE')
        have hne : x ≠ x₀ := fun h ↦
          Finset.disjoint_left.mp (hE' heE').2 hx₀e₀ (h ▸ hxe)
        exact ⟨x, Finset.mem_erase.mpr ⟨hne, hxS⟩, hxe⟩
      obtain ⟨T', hT', hT'hit⟩ := ih (q := q - 1) (by omega) V F' (fun e he ↦ hu e he.1) hl'
      refine ⟨e₀ ∪ T', (Finset.card_union_le e₀ T').trans ?_, fun e heF ↦ ?_⟩
      · rw [hu e₀ he₀]
        have : k + a * k = (a + 1) * k := by ring
        omega
      · by_cases hdisj : Disjoint e₀ e
        · obtain ⟨x, hxT', hxe⟩ := hT'hit e ⟨heF, hdisj⟩
          exact ⟨x, Finset.mem_union_right e₀ hxT', hxe⟩
        · obtain ⟨x, hxe₀, hxe⟩ := Finset.not_disjoint_iff.mp hdisj
          exact ⟨x, Finset.mem_union_left T' hxe₀, hxe⟩
    · exact ⟨∅, by simp, fun e he ↦ (hF ⟨e, he⟩).elim⟩

/-- For `k + 2 ≤ q`, if every subfamily of at most `q` edges of a `k`-uniform hypergraph admits a
`2`-transversal, then the whole hypergraph admits a `(k + 1)`-transversal: otherwise two disjoint
edges `A₁, A₂` together with one edge avoiding `insert y A₁` for each `y ∈ A₂` form at most
`k + 2` edges without a `2`-transversal. -/
theorem subfamilyTransversalBound_le_add_one {k q : ℕ} (hq : k + 2 ≤ q) :
    subfamilyTransversalBound k q 2 ≤ ((k + 1 : ℕ) : ℕ∞) := by
  classical
  refine iInf_le_of_le (k + 1) (iInf_le_of_le ?_ le_rfl)
  intro V F hu hl
  by_contra hno
  have hmiss {S : Finset V} (hS : S.card ≤ k + 1) : ∃ e ∈ F, Disjoint S e := by
    by_contra! hall
    exact hno ⟨S, hS, fun e he ↦ Finset.not_disjoint_iff.mp (hall e he)⟩
  obtain ⟨A₁, h₁, _⟩ := hmiss (S := ∅) (by simp)
  obtain ⟨A₂, h₂, hd₁₂⟩ := hmiss (S := A₁) (by rw [hu A₁ h₁]; omega)
  have hB (y : V) : ∃ e ∈ F, Disjoint (insert y A₁) e :=
    hmiss ((Finset.card_insert_le y A₁).trans (by rw [hu A₁ h₁]))
  choose B hBF hBdisj using hB
  let E : Finset (Finset V) := insert A₁ (insert A₂ (A₂.image B))
  have hEF : (↑E : Set (Finset V)) ⊆ F := by
    intro e he
    simp only [E, Finset.coe_insert, Finset.coe_image, Set.mem_insert_iff, Set.mem_image,
      Finset.mem_coe] at he
    rcases he with rfl | rfl | ⟨y, _, rfl⟩
    · exact h₁
    · exact h₂
    · exact hBF y
  have hEcard : E.card ≤ q := by
    have h1 : E.card ≤ (A₂.image B).card + 1 + 1 := by
      dsimp only [E]
      exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_insert_le _ _) 1)
    have h2 : (A₂.image B).card ≤ k := Finset.card_image_le.trans (by rw [hu A₂ h₂])
    omega
  obtain ⟨S, hScard, hhit⟩ := hl E hEF hEcard
  obtain ⟨u, huS, huA₁⟩ := hhit A₁ (by simp [E])
  obtain ⟨y, hyS, hyA₂⟩ := hhit A₂ (by simp [E])
  have hne : u ≠ y := fun h ↦ Finset.disjoint_left.mp hd₁₂ huA₁ (h.symm ▸ hyA₂)
  have hSeq : S = {u, y} := by
    refine (Finset.eq_of_subset_of_card_le ?_ (by simpa [hne] using hScard)).symm
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  obtain ⟨z, hzS, hzBy⟩ := hhit (B y)
    (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem B hyA₂)))
  rw [hSeq] at hzS
  simp only [Finset.mem_insert, Finset.mem_singleton] at hzS
  rcases hzS with rfl | rfl
  · exact Finset.disjoint_left.mp (hBdisj y) (Finset.mem_insert_of_mem huA₁) hzBy
  · exact Finset.disjoint_left.mp (hBdisj z) (Finset.mem_insert_self z A₁) hzBy

/-- If every subfamily of at most `q` edges of the complete `k`-uniform hypergraph on `Fin n`
(`k ≤ n`) admits an `a`-transversal, then `n - k + 1 ≤ subfamilyTransversalBound k q a`. -/
theorem le_subfamilyTransversalBound_of_completeUniform {n k q a : ℕ} (hkn : k ≤ n)
    (hl : ∀ E : Finset (Finset (Fin n)), (∀ e ∈ E, e.card = k) → E.card ≤ q →
      (E : Set (Finset (Fin n))).HasFiniteTransversal a) :
    ((n - k + 1 : ℕ) : ℕ∞) ≤ subfamilyTransversalBound k q a := by
  refine le_subfamilyTransversalBound_of_witness (Fin n) {e | e.card = k}
    (fun _ he ↦ he) (fun E hEF hEq ↦ hl E (fun e he ↦ hEF he) hEq) ?_
  rintro b' hb' ⟨S, hSb', hhit⟩
  have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
  have h2 : (Finset.univ : Finset (Fin n)).card = n := by simp
  obtain ⟨e, he_sub, he_card⟩ :=
    Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n)) \ S) (n := k) (by omega)
  obtain ⟨v, hvS, hve⟩ := hhit e he_card
  exact (Finset.mem_sdiff.mp (he_sub hve)).2 hvS

/-- If `q < n.choose k` (`k ≤ n`), every subfamily of at most `q` edges of the complete `k`-uniform
hypergraph on `Fin n` omits at least one `k`-set `e₀`, whose complement `univ \ e₀` is an
`(n - k)`-transversal; hence `n - k + 1 ≤ subfamilyTransversalBound k q (n - k)`. -/
theorem le_subfamilyTransversalBound_of_lt_choose {n k q : ℕ}
    (hkn : k ≤ n) (hq : q < n.choose k) :
    ((n - k + 1 : ℕ) : ℕ∞) ≤ subfamilyTransversalBound k q (n - k) := by
  refine le_subfamilyTransversalBound_of_completeUniform hkn fun E hu hEq ↦ ?_
  let P := (Finset.univ : Finset (Fin n)).powersetCard k
  have hEP : E ⊆ P := fun e he ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ e, hu e he⟩
  have hlt : E.card < P.card := by
    have hP : P.card = n.choose k := by simp [P]
    omega
  have hne : (P \ E).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
    exact (not_le_of_gt hlt) (Finset.card_le_card hemp)
  obtain ⟨e₀, he₀⟩ := hne
  have he₀_card : e₀.card = k := (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp he₀).1).2
  have he₀_not : e₀ ∉ E := (Finset.mem_sdiff.mp he₀).2
  have hScard : ((Finset.univ : Finset (Fin n)) \ e₀).card ≤ n - k := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ e₀)
    have h2 : (Finset.univ : Finset (Fin n)).card = n := by simp
    omega
  refine ⟨(Finset.univ : Finset (Fin n)) \ e₀, hScard, fun e heE ↦ ?_⟩
  by_contra! hmiss
  have hsub : e ⊆ e₀ := by
    intro v hve
    by_contra hv0
    exact hmiss v (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv0⟩) hve
  have hEq' : e = e₀ := Finset.eq_of_subset_of_card_le hsub (by rw [he₀_card, hu e heE])
  exact he₀_not (hEq' ▸ heE)

/-- On fewer than `3 * k` vertices (`1 ≤ k`), every family of at most three `k`-element sets
admits a `2`-transversal, since three nonempty sets without a `2`-transversal are pairwise
disjoint. -/
theorem hasFiniteTransversal_two_of_card_le_three {V : Type*} [Fintype V] {k : ℕ}
    (hk : 1 ≤ k) (hV : Fintype.card V < 3 * k) {E : Finset (Finset V)}
    (hu : ∀ e ∈ E, e.card = k) (hE : E.card ≤ 3) :
    (E : Set (Finset V)).HasFiniteTransversal 2 := by
  classical
  by_contra hno
  have hEne : E.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    subst hemp
    exact hno ⟨∅, by simp, by simp⟩
  obtain ⟨e₁, he₁⟩ := hEne
  have hpos₁ : 0 < e₁.card := by have : e₁.card = k := hu e₁ he₁; omega
  obtain ⟨x₁, hx₁⟩ := Finset.card_pos.mp hpos₁
  have ⟨e₂, he₂, hx₁e₂⟩ : ∃ e ∈ E, x₁ ∉ e := by
    by_contra! hall
    exact hno ⟨{x₁}, by simp, fun e he ↦ ⟨x₁, by simp, hall e he⟩⟩
  have hpos₂ : 0 < e₂.card := by have : e₂.card = k := hu e₂ he₂; omega
  obtain ⟨x₂, hx₂⟩ := Finset.card_pos.mp hpos₂
  have ⟨e₃, he₃, hx₁e₃, hx₂e₃⟩ : ∃ e ∈ E, x₁ ∉ e ∧ x₂ ∉ e := by
    by_contra! hall
    refine hno ⟨{x₁, x₂}, Finset.card_le_two, fun e he ↦ ?_⟩
    by_cases hx : x₁ ∈ e
    · exact ⟨x₁, by simp, hx⟩
    · exact ⟨x₂, by simp, hall e he hx⟩
  have he₁₂ : e₁ ≠ e₂ := fun h ↦ hx₁e₂ (h ▸ hx₁)
  have he₁₃ : e₁ ≠ e₃ := fun h ↦ hx₁e₃ (h ▸ hx₁)
  have he₂₃ : e₂ ≠ e₃ := fun h ↦ hx₂e₃ (h ▸ hx₂)
  have hEeq : E = {e₁, e₂, e₃} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro e he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl; exact he₁; exact he₂; exact he₃
    · simpa [he₁₂, he₁₃, he₂₃] using hE
  have hdisj {a b c : Finset V} (hc : c ∈ E)
      (hcov : ∀ e ∈ E, e = a ∨ e = b ∨ e = c) : Disjoint a b := by
    by_contra hnd
    obtain ⟨u, hua, hub⟩ := Finset.not_disjoint_iff.mp hnd
    have hposc : 0 < c.card := by have : c.card = k := hu c hc; omega
    obtain ⟨w, hwc⟩ := Finset.card_pos.mp hposc
    refine hno ⟨{u, w}, Finset.card_le_two, fun e he ↦ ?_⟩
    rcases hcov e he with rfl | rfl | rfl
    · exact ⟨u, by simp, hua⟩
    · exact ⟨u, by simp, hub⟩
    · exact ⟨w, by simp, hwc⟩
  have hd₁₂ : Disjoint e₁ e₂ := hdisj he₃ fun e he ↦ by simpa [hEeq] using he
  have hd₁₃ : Disjoint e₁ e₃ := hdisj he₂ fun e he ↦ by
    rw [hEeq] at he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl rfl)
  have hd₂₃ : Disjoint e₂ e₃ := hdisj he₁ fun e he ↦ by
    rw [hEeq] at he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  have hcard : ((e₁ ∪ e₂) ∪ e₃).card = 3 * k := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd₁₃, hd₂₃⟩),
      Finset.card_union_of_disjoint hd₁₂, hu e₁ he₁, hu e₂ he₂, hu e₃ he₃]
    omega
  have hle : ((e₁ ∪ e₂) ∪ e₃).card ≤ Fintype.card V := Finset.card_le_univ _
  omega

end SubfamilyTransversalBounds

/-- Least number of edges in an intersecting `r`-uniform family with transversal size `r`.
Infinity records a missing witness. -/
noncomputable def minIntersectingEdges (r : ℕ) : ℕ∞ :=
  ⨅ (n : ℕ) (H : Finset (Finset (Fin n))) (_ : H.IsUniform r)
    (_ : (H : Set (Finset (Fin n))).Intersecting)
    (_ : (H : Set (Finset (Fin n))).HasFiniteTransversal r)
    (_ : ¬ (H : Set (Finset (Fin n))).HasFiniteTransversal (r - 1)), (H.card : ℕ∞)

/-- Least vertex count forcing the Brown--Erdős--Sós little-o conclusion.
Infinity records the absence of a finite threshold. -/
noncomputable def sparseConfigurationThreshold (r e : ℕ) : ℕ∞ :=
  ⨅ (v : ℕ) (_ : (fun n ↦ (configurationExtremalNumber n r v e : ℝ))
    =o[atTop] (fun n ↦ (n : ℝ) ^ 2)), (v : ℕ∞)

/-- Edge density normalized by the number of possible uniform edges. -/
noncomputable def edgeDensity {n : ℕ} (r : ℕ) (H : Finset (Finset (Fin n))) : ℝ :=
  (H.card : ℝ) / n.choose r

/-- A density increase on growing induced vertex sets for every growing host sequence.
The boolean chooses the strict or weak lower bound at the initial density. -/
def HasDensityJump (r : ℕ) (α β : ℝ) (strict : Bool) : Prop :=
  ∀ (v : ℕ → ℕ), Tendsto v atTop atTop →
    ∀ G : (n : ℕ) → Finset (Finset (Fin (v n))),
      (∀ n, (G n).IsUniform r) →
      (if strict then α < atTop.liminf (fun n ↦ edgeDensity r (G n))
        else α ≤ atTop.liminf (fun n ↦ edgeDensity r (G n))) →
      ∃ S : (n : ℕ) → Finset (Fin (v n)),
        Tendsto (fun n ↦ (S n).card) atTop atTop ∧
        β < atTop.liminf (fun n ↦ ((G n).hypergraphInduce (S n)).card /
          ((S n).card.choose r : ℝ))

open scoped Classical in
/-- The least size above which a coloring gives both colors a positive share of every
induced complete uniform hypergraph. Positivity at `α = 0` retains the Ramsey convention. -/
noncomputable def balancedColoringThreshold (n r : ℕ) (α : ℝ) : ℕ :=
  sInf {m | ∃ c : Finset (Fin n) → Bool, ∀ X : Finset (Fin n), m ≤ X.card →
    ∀ b : Bool, let count := ((X.powersetCard r).filter (fun e ↦ c e = b)).card
    0 < count ∧ α * (X.card.choose r : ℝ) ≤ count}

section LocalTransversalBounds

/-- Lower-bound witness rule for `localTransversalBound`. -/
theorem le_localTransversalBound_of_witness {r v a b n : ℕ}
    (H : Finset (Finset (Fin n))) (hu : H.IsUniform r)
    (hl : ∀ S : Finset (Fin n), S.card ≤ v →
      (H.hypergraphInduce S : Set (Finset (Fin n))).HasFiniteTransversal a)
    (hno : ∀ b' < b, ¬ (H : Set (Finset (Fin n))).HasFiniteTransversal b') :
    (b : ℕ∞) ≤ localTransversalBound r v a := by
  refine le_iInf₂ fun b' hb' ↦ ?_
  by_contra hlt
  have hlt' : b' < b := by exact_mod_cast lt_of_not_ge hlt
  exact hno b' hlt' (hb' n H hu hl)

/-- Anti-monotonicity of `localTransversalBound` in the local vertex threshold `v`. -/
theorem localTransversalBound_anti_v {r v₁ v₂ a : ℕ} (hv : v₁ ≤ v₂) :
    localTransversalBound r v₂ a ≤ localTransversalBound r v₁ a := by
  refine le_iInf₂ fun b hb ↦ iInf₂_le b fun n H hu hl ↦ ?_
  exact hb n H hu fun S hSv ↦ hl S (hSv.trans hv)

/-- Equivalence of the local `(v, 1)` transversal property with the nonempty-subfamily
common-vertex condition. -/
private theorem locallyBounded_one_iff {V : Type*} [DecidableEq V]
    (H : Finset (Finset V)) (v : ℕ) :
    (∀ S : Finset V, S.card ≤ v →
      (H.hypergraphInduce S : Set (Finset V)).HasFiniteTransversal 1) ↔
      ∀ E ⊆ H, E.Nonempty → (E.biUnion id).card ≤ v → ∃ x : V, ∀ e ∈ E, x ∈ e := by
  constructor
  · intro hl E hEH hne hcard
    obtain ⟨S, hS1, hShit⟩ := hl (E.biUnion id) hcard
    obtain ⟨e₀, he₀⟩ := hne
    obtain ⟨x, hxS, _⟩ := hShit e₀ (Finset.mem_filter.mpr
      ⟨hEH he₀, Finset.subset_biUnion_of_mem id he₀⟩)
    have hSeq : S = {x} := by
      have hneS : S.Nonempty := ⟨x, hxS⟩
      obtain ⟨y, hy⟩ := Finset.card_eq_one.mp (le_antisymm hS1 (Finset.card_pos.mpr hneS))
      have : x = y := by simpa [hy] using hxS
      exact this ▸ hy
    refine ⟨x, fun e heE ↦ ?_⟩
    obtain ⟨z, hzS, hze⟩ := hShit e (Finset.mem_filter.mpr
      ⟨hEH heE, Finset.subset_biUnion_of_mem id heE⟩)
    rw [hSeq, Finset.mem_singleton] at hzS
    exact hzS ▸ hze
  · intro h S hSv
    by_cases hne : (H.hypergraphInduce S).Nonempty
    · have hsub : (H.hypergraphInduce S).biUnion id ⊆ S := by
        intro x hx
        rcases Finset.mem_biUnion.mp hx with ⟨e, he, hxe⟩
        exact (Finset.mem_filter.mp he).2 hxe
      obtain ⟨x, hx⟩ := h (H.hypergraphInduce S) (Finset.filter_subset _ H) hne
        ((Finset.card_le_card hsub).trans hSv)
      exact ⟨{x}, by simp, fun e he ↦ ⟨x, Finset.mem_singleton_self x, hx e he⟩⟩
    · refine ⟨∅, by simp, fun e he ↦ ?_⟩
      exact (hne ⟨e, he⟩).elim

/-- Any non-concurrent nonempty subfamily of a locally `(v, 1)` hypergraph spans at least
`v + 1` vertices. -/
private theorem union_card_gt_of_empty_inter {V : Type*} [DecidableEq V]
    {H : Finset (Finset V)} {v : ℕ}
    (hl : ∀ S : Finset V, S.card ≤ v →
      (H.hypergraphInduce S : Set (Finset V)).HasFiniteTransversal 1)
    {E : Finset (Finset V)} (hEH : E ⊆ H) (hne : E.Nonempty)
    (hno : ∀ x : V, ¬ ∀ e ∈ E, x ∈ e) :
    v + 1 ≤ (E.biUnion id).card := by
  by_contra hlt
  have hle : (E.biUnion id).card ≤ v := by omega
  obtain ⟨x, hx⟩ := (locallyBounded_one_iff H v).mp hl E hEH hne hle
  exact hno x hx

/-- For any `r ≥ 1` and `v < 2 * r`, `localTransversalBound r v 1 = ⊤` (no finite bound exists). -/
theorem localTransversalBound_eq_top_of_lt_two_mul {r v : ℕ} (hr : 1 ≤ r) (hv : v < 2 * r) :
    localTransversalBound r v 1 = ⊤ := by
  refine eq_top_iff.mpr (le_iInf₂ fun b hb ↦ ?_)
  exfalso
  let m := b + 1
  let n := m * r
  let edge (i : Fin m) : Finset (Fin n) :=
    Finset.univ.filter fun x : Fin n ↦ i.val * r ≤ x.val ∧ x.val < (i.val + 1) * r
  let H : Finset (Finset (Fin n)) := Finset.univ.image edge
  have hedge_card : ∀ i : Fin m, (edge i).card = r := by
    intro i
    let f (j : Fin r) : Fin n :=
      ⟨i.val * r + j.val, by
        have hi : i.val < m := i.isLt
        have hj : j.val < r := j.isLt
        have h1 : (i.val + 1) * r ≤ m * r := Nat.mul_le_mul_right r (Nat.succ_le_of_lt hi)
        have h2 : i.val * r + r = (i.val + 1) * r := by ring
        dsimp [n]
        omega⟩
    have hf_inj : Function.Injective f := fun a c h ↦ Fin.ext (by
      have := congrArg Fin.val h; dsimp [f] at this; omega)
    have heq : edge i = Finset.univ.image f := by
      ext x
      simp only [edge, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro ⟨h1, h2⟩
        have h3 : i.val * r + r = (i.val + 1) * r := by ring
        exact ⟨⟨x.val - i.val * r, by omega⟩, Fin.ext (by dsimp [f]; omega)⟩
      · rintro ⟨j, rfl⟩
        have hj : j.val < r := j.isLt
        have h3 : i.val * r + r = (i.val + 1) * r := by ring
        dsimp [f]
        omega
    rw [heq, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
  have hedge_disj : ∀ i j : Fin m, i ≠ j → Disjoint (edge i) (edge j) := by
    intro i j hij
    refine Finset.disjoint_left.mpr fun x hxi hxj ↦ hij ?_
    simp only [edge, Finset.mem_filter, Finset.mem_univ, true_and] at hxi hxj
    apply Fin.ext
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (i.val + 1) * r ≤ j.val * r := Nat.mul_le_mul_right r (Nat.succ_le_of_lt hlt)
      linarith
    · have : (j.val + 1) * r ≤ i.val * r := Nat.mul_le_mul_right r (Nat.succ_le_of_lt hgt)
      linarith
  have hu : H.IsUniform r := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
    exact hedge_card i
  have hl : ∀ S : Finset (Fin n), S.card ≤ v →
      (H.hypergraphInduce S : Set (Finset (Fin n))).HasFiniteTransversal 1 := by
    rw [locallyBounded_one_iff]
    intro E hEH hne hcard
    by_cases hE1 : E.card = 1
    · obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp hE1
      have hcard_e : e.card = r := hu e (hEH (Finset.mem_singleton_self e))
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < e.card)
      exact ⟨x, by simpa using hx⟩
    · have h2 : 2 ≤ E.card := by
        have := Finset.card_pos.mpr hne
        omega
      obtain ⟨e₁, he₁, e₂, he₂, hne12⟩ := Finset.one_lt_card.mp (by omega : 1 < E.card)
      rcases Finset.mem_image.mp (hEH he₁) with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp (hEH he₂) with ⟨j, _, rfl⟩
      have hij : i ≠ j := fun h ↦ hne12 (by rw [h])
      have hsub : edge i ∪ edge j ⊆ E.biUnion id :=
        Finset.union_subset (Finset.subset_biUnion_of_mem id he₁)
          (Finset.subset_biUnion_of_mem id he₂)
      have hunion_card : (edge i ∪ edge j).card = 2 * r := by
        rw [Finset.card_union_of_disjoint (hedge_disj i j hij), hedge_card i, hedge_card j]
        ring
      have := Finset.card_le_card hsub
      omega
  obtain ⟨S, hSb, hShit⟩ := hb n H hu hl
  have hge : m ≤ S.card := by
    have hinj : ∀ i : Fin m, ∃ x ∈ S, x ∈ edge i := fun i ↦
      hShit (edge i) (Finset.mem_image_of_mem edge (Finset.mem_univ i))
    choose f hfS hfe using hinj
    have hf_inj : Function.Injective f := by
      intro i j hij
      by_contra hne
      exact Finset.disjoint_left.mp (hedge_disj i j hne) (hfe i) (hij ▸ hfe j)
    calc m = (Finset.univ : Finset (Fin m)).card := by simp
      _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hf_inj).symm
      _ ≤ S.card := Finset.card_le_card (Finset.image_subset_iff.mpr fun i _ ↦ hfS i)
  omega

/-- Pairwise intersection: for `2 * r ≤ v`, every two edges of an `r`-uniform locally `(v, 1)`
hypergraph intersect. -/
private theorem pairwise_inter_nonempty {V : Type*} [DecidableEq V]
    {H : Finset (Finset V)} {r v : ℕ} (hu : H.IsUniform r)
    (hl : ∀ S : Finset V, S.card ≤ v →
      (H.hypergraphInduce S : Set (Finset V)).HasFiniteTransversal 1)
    (hv : 2 * r ≤ v) {e₁ e₂ : Finset V} (h₁ : e₁ ∈ H) (h₂ : e₂ ∈ H) :
    (e₁ ∩ e₂).Nonempty := by
  have hsub : ({e₁, e₂} : Finset (Finset V)) ⊆ H := by
    intro e he
    rcases Finset.mem_insert.mp he with rfl | he'
    · exact h₁
    · exact (Finset.mem_singleton.mp he') ▸ h₂
  have hunion : (({e₁, e₂} : Finset (Finset V)).biUnion id).card ≤ v := by
    have heq : ({e₁, e₂} : Finset (Finset V)).biUnion id = e₁ ∪ e₂ := by ext x; simp
    rw [heq]
    calc (e₁ ∪ e₂).card ≤ e₁.card + e₂.card := Finset.card_union_le e₁ e₂
      _ = 2 * r := by rw [hu e₁ h₁, hu e₂ h₂]; ring
      _ ≤ v := hv
  obtain ⟨x, hx⟩ := (locallyBounded_one_iff H v).mp hl {e₁, e₂} hsub ⟨e₁, by simp⟩ hunion
  exact ⟨x, Finset.mem_inter.mpr ⟨hx e₁ (by simp), hx e₂ (by simp)⟩⟩

/-- Three-Helly lemma: for `3 ≤ r` and `3 * r - 3 ≤ v`, every three edges of an `r`-uniform
locally `(v, 1)` hypergraph share a common vertex. -/
private theorem three_helly {V : Type*} [DecidableEq V]
    {H : Finset (Finset V)} {r v : ℕ} (hr : 3 ≤ r) (hu : H.IsUniform r)
    (hl : ∀ S : Finset V, S.card ≤ v →
      (H.hypergraphInduce S : Set (Finset V)).HasFiniteTransversal 1)
    (hv : 3 * r - 3 ≤ v) {e₁ e₂ e₃ : Finset V} (h₁ : e₁ ∈ H) (h₂ : e₂ ∈ H) (h₃ : e₃ ∈ H) :
    ∃ x : V, x ∈ e₁ ∧ x ∈ e₂ ∧ x ∈ e₃ := by
  have hv2 : 2 * r ≤ v := by omega
  obtain ⟨a, ha⟩ := pairwise_inter_nonempty hu hl hv2 h₁ h₂
  obtain ⟨b, hb⟩ := pairwise_inter_nonempty hu hl hv2 h₁ h₃
  obtain ⟨c, hc⟩ := pairwise_inter_nonempty hu hl hv2 h₂ h₃
  by_cases ha3 : a ∈ e₃
  · exact ⟨a, (Finset.mem_inter.mp ha).1, (Finset.mem_inter.mp ha).2, ha3⟩
  by_cases hb2 : b ∈ e₂
  · exact ⟨b, (Finset.mem_inter.mp hb).1, hb2, (Finset.mem_inter.mp hb).2⟩
  by_cases hc1 : c ∈ e₁
  · exact ⟨c, hc1, (Finset.mem_inter.mp hc).1, (Finset.mem_inter.mp hc).2⟩
  have hsub : ({e₁, e₂, e₃} : Finset (Finset V)) ⊆ H := by
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl <;> assumption
  have heq : ({e₁, e₂, e₃} : Finset (Finset V)).biUnion id = e₁ ∪ e₂ ∪ e₃ := by
    ext x; simp
  have hbc : b ≠ c := fun h ↦ hb2 (h ▸ (Finset.mem_inter.mp hc).1)
  have hunion : (e₁ ∪ e₂ ∪ e₃).card ≤ 3 * r - 3 := by
    have h12 : (e₁ ∪ e₂).card ≤ 2 * r - 1 := by
      have := Finset.card_union_add_card_inter e₁ e₂
      have hpos : 1 ≤ (e₁ ∩ e₂).card := Finset.card_pos.mpr ⟨a, ha⟩
      rw [hu e₁ h₁, hu e₂ h₂] at this
      omega
    have h123 : ((e₁ ∪ e₂) ∩ e₃).card ≥ 2 := by
      have hb_in : b ∈ (e₁ ∪ e₂) ∩ e₃ :=
        Finset.mem_inter.mpr ⟨Finset.mem_union_left _ (Finset.mem_inter.mp hb).1,
          (Finset.mem_inter.mp hb).2⟩
      have hc_in : c ∈ (e₁ ∪ e₂) ∩ e₃ :=
        Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (Finset.mem_inter.mp hc).1,
          (Finset.mem_inter.mp hc).2⟩
      exact Finset.one_lt_card.mpr ⟨b, hb_in, c, hc_in, hbc⟩
    have := Finset.card_union_add_card_inter (e₁ ∪ e₂) e₃
    rw [hu e₃ h₃] at this
    omega
  obtain ⟨x, hx⟩ := (locallyBounded_one_iff H v).mp hl {e₁, e₂, e₃} hsub ⟨e₁, by simp⟩
    (by rw [heq]; omega)
  exact ⟨x, hx e₁ (by simp), hx e₂ (by simp), hx e₃ (by simp)⟩

/-- Step-monotonicity via private-vertex lift: adjoining a distinct fresh vertex to every edge
raises uniformity from `r` to `r + 1` and increases the minimum union of any non-concurrent
subfamily by at least `4` (since by 3-Helly every non-concurrent subfamily has at least `4`
edges). -/
theorem localTransversalBound_step_four {r v : ℕ} (hr : 3 ≤ r) (hv : 3 * r - 3 ≤ v) :
    localTransversalBound r v 1 ≤ localTransversalBound (r + 1) (v + 4) 1 := by
  refine le_iInf₂ fun b hb ↦ iInf₂_le b fun n H hu hl ↦ ?_
  classical
  let eList := H.toList
  have hnodup : eList.Nodup := Finset.nodup_toList H
  have hmem_eList : ∀ e, e ∈ eList ↔ e ∈ H := fun _ ↦ Finset.mem_toList
  let m := eList.length
  let N := n + m
  let inlEmb : Fin n ↪ Fin N := Fin.castLEEmb (Nat.le_add_right n m)
  let auxV (i : Fin m) : Fin N := ⟨n + i.val, Nat.add_lt_add_left i.isLt n⟩
  let liftIdx (i : Fin m) : Finset (Fin N) :=
    insert (auxV i) ((eList.get i).map inlEmb)
  let H' : Finset (Finset (Fin N)) := Finset.univ.image liftIdx
  have haux_not_inl : ∀ (i : Fin m) (e : Finset (Fin n)), auxV i ∉ e.map inlEmb := by
    intro i e hmem
    rcases Finset.mem_map.mp hmem with ⟨x, _, hx⟩
    have hvx : x.val = n + i.val := by
      simpa [inlEmb, auxV] using congrArg Fin.val hx
    have := x.isLt
    omega
  have haux_inj : Function.Injective auxV := by
    intro i j hij
    apply Fin.ext
    have : n + i.val = n + j.val := congrArg Fin.val hij
    omega
  have hu' : H'.IsUniform (r + 1) := by
    intro e' he'
    rcases Finset.mem_image.mp he' with ⟨i, _, rfl⟩
    simp only [liftIdx]
    rw [Finset.card_insert_of_notMem (haux_not_inl i (eList.get i)), Finset.card_map]
    have hi : eList.get i ∈ H := (hmem_eList _).mp (List.get_mem eList i)
    rw [hu _ hi]
  have hl' : ∀ S : Finset (Fin N), S.card ≤ v + 4 →
      (H'.hypergraphInduce S : Set (Finset (Fin N))).HasFiniteTransversal 1 := by
    rw [locallyBounded_one_iff]
    intro E' hE'H' hne' hcard'
    let idxs : Finset (Fin m) := Finset.univ.filter fun i ↦ liftIdx i ∈ E'
    have hE'_eq : E' = idxs.image liftIdx := by
      ext e'
      simp only [Finset.mem_image, idxs, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro he'
        rcases Finset.mem_image.mp (hE'H' he') with ⟨i, _, rfl⟩
        exact ⟨i, he', rfl⟩
      · rintro ⟨i, hi, rfl⟩
        exact hi
    let E : Finset (Finset (Fin n)) := idxs.image fun i ↦ eList.get i
    have hEH : E ⊆ H := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
      exact (hmem_eList _).mp (List.get_mem eList i)
    have hne : E.Nonempty := by
      obtain ⟨e', he'⟩ := hne'
      rw [hE'_eq] at he'
      rcases Finset.mem_image.mp he' with ⟨i, hi, rfl⟩
      exact ⟨eList.get i, Finset.mem_image_of_mem _ hi⟩
    have hE_card_eq : E.card = idxs.card := by
      refine Finset.card_image_of_injOn fun i _ j _ hij ↦ ?_
      exact List.nodup_iff_injective_get.mp hnodup hij
    have h_union_eq : (E'.biUnion id).card = (E.biUnion id).card + idxs.card := by
      let oldPart : Finset (Fin N) := (E.biUnion id).map inlEmb
      let newPart : Finset (Fin N) := idxs.image auxV
      have hpart : E'.biUnion id = oldPart ∪ newPart := by
        ext x
        simp only [Finset.mem_biUnion, id_eq, hE'_eq, Finset.mem_image, Finset.mem_union,
          oldPart, newPart, Finset.mem_map, E]
        constructor
        · rintro ⟨_, ⟨i, hi, rfl⟩, hx⟩
          simp only [liftIdx, Finset.mem_insert, Finset.mem_map] at hx
          rcases hx with rfl | ⟨y, hy, rfl⟩
          · exact Or.inr ⟨i, hi, rfl⟩
          · exact Or.inl ⟨y, ⟨eList.get i, ⟨i, hi, rfl⟩, hy⟩, rfl⟩
        · rintro (⟨y, ⟨_, ⟨i, hi, rfl⟩, hy⟩, rfl⟩ | ⟨i, hi, rfl⟩)
          · refine ⟨liftIdx i, ⟨i, hi, rfl⟩, ?_⟩
            exact Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ hy)
          · exact ⟨liftIdx i, ⟨i, hi, rfl⟩, Finset.mem_insert_self _ _⟩
      have hdisj : Disjoint oldPart newPart := by
        refine Finset.disjoint_left.mpr fun x hxo hxn ↦ ?_
        rcases Finset.mem_map.mp hxo with ⟨y, _, rfl⟩
        rcases Finset.mem_image.mp hxn with ⟨i, _, hi⟩
        have hvx : n + i.val = y.val := by
          simpa [inlEmb, auxV] using congrArg Fin.val hi
        have := y.isLt
        omega
      rw [hpart, Finset.card_union_of_disjoint hdisj, Finset.card_map,
        Finset.card_image_of_injective _ haux_inj]
    have hconc_of_le3 : E.card ≤ 3 → ∃ x : Fin n, ∀ e ∈ E, x ∈ e := by
      intro hE_le3
      have hE_pos : 1 ≤ E.card := Finset.card_pos.mpr hne
      have hcases : E.card = 1 ∨ E.card = 2 ∨ E.card = 3 := by omega
      rcases hcases with h1 | h2 | h3
      · obtain ⟨e₁, he₁⟩ := Finset.card_eq_one.mp h1
        have hcard1 : e₁.card = r := hu e₁ (hEH (by rw [he₁]; simp))
        obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < e₁.card)
        exact ⟨x, fun e he ↦ by rw [he₁, Finset.mem_singleton] at he; exact he ▸ hx⟩
      · obtain ⟨e₁, e₂, _, he12⟩ := Finset.card_eq_two.mp h2
        obtain ⟨x, hx⟩ := pairwise_inter_nonempty hu hl (by omega)
          (hEH (show e₁ ∈ E by rw [he12]; simp)) (hEH (show e₂ ∈ E by rw [he12]; simp))
        refine ⟨x, fun e he ↦ ?_⟩
        rw [he12] at he
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl
        · exact (Finset.mem_inter.mp hx).1
        · exact (Finset.mem_inter.mp hx).2
      · obtain ⟨e₁, e₂, e₃, _, _, _, he123⟩ := Finset.card_eq_three.mp h3
        obtain ⟨x, hx1, hx2, hx3⟩ := three_helly hr hu hl hv
          (hEH (show e₁ ∈ E by rw [he123]; simp))
          (hEH (show e₂ ∈ E by rw [he123]; simp))
          (hEH (show e₃ ∈ E by rw [he123]; simp))
        refine ⟨x, fun e he ↦ ?_⟩
        rw [he123] at he
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl <;> assumption
    have hconc : ∃ x : Fin n, ∀ e ∈ E, x ∈ e := by
      by_cases hE_ge4 : 4 ≤ E.card
      · have hE_union_le : (E.biUnion id).card ≤ v := by
          rw [h_union_eq] at hcard'; omega
        exact (locallyBounded_one_iff H v).mp hl E hEH hne hE_union_le
      · exact hconc_of_le3 (by omega)
    obtain ⟨x, hx⟩ := hconc
    refine ⟨inlEmb x, fun e' he' ↦ ?_⟩
    rw [hE'_eq] at he'
    rcases Finset.mem_image.mp he' with ⟨i, hi, rfl⟩
    exact Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ (hx _ (Finset.mem_image_of_mem _ hi)))
  obtain ⟨S', hS'b, hS'hit⟩ := hb N H' hu' hl'
  have hpick : ∀ i : Fin m, ∃ y : Fin n, y ∈ eList.get i := fun i ↦
    Finset.card_pos.mp (by
      have := hu (eList.get i) ((hmem_eList _).mp (List.get_mem eList i))
      omega)
  choose pickEdge hpick_mem using hpick
  let proj : Fin N → Fin n := fun x ↦
    if hx : x.val < n then ⟨x.val, hx⟩
    else pickEdge ⟨x.val - n, by omega⟩
  refine ⟨S'.image proj, Finset.card_image_le.trans hS'b, fun e heH ↦ ?_⟩
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp ((hmem_eList e).mpr heH)
  have he'_mem : liftIdx i ∈ H' := Finset.mem_image_of_mem liftIdx (Finset.mem_univ i)
  obtain ⟨x, hxS', hxe'⟩ := hS'hit (liftIdx i) he'_mem
  refine ⟨proj x, Finset.mem_image_of_mem proj hxS', ?_⟩
  simp only [liftIdx, Finset.mem_insert, Finset.mem_map] at hxe'
  rcases hxe' with rfl | ⟨y, hy, rfl⟩
  · have hge : ¬ (auxV i).val < n := by dsimp [auxV]; omega
    have hidx : (⟨(auxV i).val - n, by dsimp [auxV]; omega⟩ : Fin m) = i :=
      Fin.ext (by dsimp [auxV]; omega)
    have hdef : proj (auxV i) = pickEdge i := by
      simp only [proj, hge, ↓reduceDIte, hidx]
    rw [hdef, ← hi]
    exact hpick_mem i
  · have hlt : (inlEmb y).val < n := by simp [inlEmb]
    have hdef : proj (inlEmb y) = y := by
      simp only [proj, hlt, ↓reduceDIte]
      exact Fin.ext (by simp [inlEmb])
    rw [hdef, ← hi]
    exact hy

/-- Minimum-pair lemma: if `H` is `r`-uniform, locally `(v, 1)`-bounded with `v ≥ 3 * r - 3`,
and has no transversal of size at most `k`, then every two edges intersect in at least `k + 1`
vertices. -/
private theorem inter_card_gt_of_no_transversal {V : Type*} [DecidableEq V]
    {H : Finset (Finset V)} {r v k : ℕ}
    (hr : 3 ≤ r) (hu : H.IsUniform r)
    (hl : ∀ S : Finset V, S.card ≤ v →
      (H.hypergraphInduce S : Set (Finset V)).HasFiniteTransversal 1)
    (hv : 3 * r - 3 ≤ v) (hno : ¬ (H : Set (Finset V)).HasFiniteTransversal k)
    {e₁ e₂ : Finset V} (h₁ : e₁ ∈ H) (h₂ : e₂ ∈ H) :
    k + 1 ≤ (e₁ ∩ e₂).card := by
  by_contra hlt
  push Not at hlt
  apply hno
  refine ⟨e₁ ∩ e₂, by omega, fun e he ↦ ?_⟩
  obtain ⟨x, hx1, hx2, hx3⟩ := three_helly hr hu hl hv h₁ h₂ he
  exact ⟨x, Finset.mem_inter.mpr ⟨hx1, hx2⟩, hx3⟩

/-- General complete-core lower bound with disjoint tails:
given `k ≥ 1`, `1 ≤ p ≤ r`, and `v`, if every `s ≥ 2` and `u ∈ [p, p + k]` satisfying
`s * p ≤ (s - 1) * u` obeys `v + 1 ≤ u + s * (r - p)`, then `K_{p+k}^{(p)}` plus disjoint
`(r - p)`-tails certifies `k + 1 ≤ localTransversalBound r v 1`. -/
theorem complete_core_lower_bound {r v k p : ℕ} (hk : 1 ≤ k) (hp1 : 1 ≤ p) (hpr : p ≤ r)
    (hcond : ∀ s u : ℕ, 2 ≤ s → u ≤ p + k → p ≤ u → s * p ≤ (s - 1) * u →
      v + 1 ≤ u + s * (r - p)) :
    ((k + 1 : ℕ) : ℕ∞) ≤ localTransversalBound r v 1 := by
  let m := p + k
  let tail := r - p
  let Aset : Finset (Finset (Fin m)) := (Finset.univ : Finset (Fin m)).powersetCard p
  let AList := Aset.toList
  let numEdges := AList.length
  let n := m + numEdges * tail
  let coreEmb : Fin m ↪ Fin n := Fin.castLEEmb (Nat.le_add_right m (numEdges * tail))
  let tailSet (i : Fin numEdges) : Finset (Fin n) :=
    Finset.univ.filter fun x : Fin n ↦
      m + i.val * tail ≤ x.val ∧ x.val < m + (i.val + 1) * tail
  let edge (i : Fin numEdges) : Finset (Fin n) := (AList.get i).map coreEmb ∪ tailSet i
  let H : Finset (Finset (Fin n)) := Finset.univ.image edge
  have htail_card : ∀ i : Fin numEdges, (tailSet i).card = tail := by
    intro i
    let f (j : Fin tail) : Fin n :=
      ⟨m + i.val * tail + j.val, by
        have hi : i.val < numEdges := i.isLt
        have hj : j.val < tail := j.isLt
        have h1 : (i.val + 1) * tail ≤ numEdges * tail :=
          Nat.mul_le_mul_right tail (Nat.succ_le_of_lt hi)
        have h2 : i.val * tail + tail = (i.val + 1) * tail := by ring
        dsimp [n]; omega⟩
    have hf_inj : Function.Injective f := fun a b h ↦ Fin.ext (by
      have := congrArg Fin.val h; dsimp [f] at this; omega)
    have heq : tailSet i = Finset.univ.image f := by
      ext x
      simp only [tailSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro ⟨h1, h2⟩
        have h3 : i.val * tail + tail = (i.val + 1) * tail := by ring
        exact ⟨⟨x.val - (m + i.val * tail), by omega⟩, Fin.ext (by dsimp [f]; omega)⟩
      · rintro ⟨j, rfl⟩
        have hj : j.val < tail := j.isLt
        have h3 : i.val * tail + tail = (i.val + 1) * tail := by ring
        dsimp [f]; omega
    rw [heq, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
  have hcore_disj_tail : ∀ (A : Finset (Fin m)) (j : Fin numEdges),
      Disjoint (A.map coreEmb) (tailSet j) := by
    intro A j
    refine Finset.disjoint_left.mpr fun x hxc hxt ↦ ?_
    rcases Finset.mem_map.mp hxc with ⟨a, _, rfl⟩
    have h1 := (Finset.mem_filter.mp hxt).2.1
    have h2 : (coreEmb a).val = a.val := by simp [coreEmb]
    have h3 : a.val < m := a.isLt
    omega
  have htail_disj : ∀ i j : Fin numEdges, i ≠ j → Disjoint (tailSet i) (tailSet j) := by
    intro i j hij
    refine Finset.disjoint_left.mpr fun x hxi hxj ↦ hij ?_
    simp only [tailSet, Finset.mem_filter, Finset.mem_univ, true_and] at hxi hxj
    apply Fin.ext
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (i.val + 1) * tail ≤ j.val * tail := Nat.mul_le_mul_right tail (Nat.succ_le_of_lt hlt)
      linarith
    · have : (j.val + 1) * tail ≤ i.val * tail := Nat.mul_le_mul_right tail (Nat.succ_le_of_lt hgt)
      linarith
  have hget_card : ∀ i : Fin numEdges, (AList.get i).card = p := by
    intro i
    have hmem : AList.get i ∈ Aset := Finset.mem_toList.mp (List.get_mem AList i)
    exact (Finset.mem_powersetCard.mp hmem).2
  have hu : H.IsUniform r := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
    rw [Finset.card_union_of_disjoint (hcore_disj_tail _ _), Finset.card_map, hget_card i,
      htail_card i]
    dsimp [tail]; omega
  have hl : ∀ S : Finset (Fin n), S.card ≤ v →
      (H.hypergraphInduce S : Set (Finset (Fin n))).HasFiniteTransversal 1 := by
    rw [locallyBounded_one_iff]
    intro E hEH hne hcard
    let idxs : Finset (Fin numEdges) := Finset.univ.filter fun i ↦ edge i ∈ E
    have hE_eq : E = idxs.image edge := by
      ext e
      simp only [Finset.mem_image, idxs, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro he
        rcases Finset.mem_image.mp (hEH he) with ⟨i, _, rfl⟩
        exact ⟨i, he, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        exact hi
    by_cases hI : ∃ a : Fin m, ∀ i ∈ idxs, a ∈ AList.get i
    · obtain ⟨a, ha⟩ := hI
      refine ⟨coreEmb a, fun e he ↦ ?_⟩
      rw [hE_eq] at he
      rcases Finset.mem_image.mp he with ⟨i, hi, rfl⟩
      exact Finset.mem_union_left _ (Finset.mem_map_of_mem _ (ha i hi))
    · push Not at hI
      let s := idxs.card
      let U : Finset (Fin m) := idxs.biUnion fun i ↦ AList.get i
      have hi₀_ex : ∃ i₀ ∈ idxs, True := by
        obtain ⟨e₀, he₀⟩ := hne
        rw [hE_eq] at he₀
        rcases Finset.mem_image.mp he₀ with ⟨i₀, hi₀, _⟩
        exact ⟨i₀, hi₀, trivial⟩
      obtain ⟨i₀, hi₀, _⟩ := hi₀_ex
      have hpU : p ≤ U.card := by
        calc p = (AList.get i₀).card := (hget_card i₀).symm
          _ ≤ U.card := Finset.card_le_card (Finset.subset_biUnion_of_mem _ hi₀)
      have hU_le_m : U.card ≤ m := (Finset.card_le_univ U).trans (by simp [m])
      have hs_pos : 1 ≤ s := Finset.card_pos.mpr ⟨i₀, hi₀⟩
      have hU_lb : U.card ≤ s * U.card - s * p := by
        have hsum_eq : ∑ i ∈ idxs, (U \ AList.get i).card = s * U.card - s * p := by
          have h1 : ∀ i ∈ idxs, (U \ AList.get i).card = U.card - p := fun i hi ↦ by
            rw [Finset.card_sdiff_of_subset (Finset.subset_biUnion_of_mem _ hi), hget_card i]
          rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, Nat.mul_sub_left_distrib]
        have hcov : U ⊆ idxs.biUnion fun i ↦ U \ AList.get i := by
          intro a ha
          obtain ⟨i, hi, hnot⟩ := hI a
          exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_sdiff.mpr ⟨ha, hnot⟩⟩
        calc U.card ≤ (idxs.biUnion fun i ↦ U \ AList.get i).card := Finset.card_le_card hcov
          _ ≤ ∑ i ∈ idxs, (U \ AList.get i).card := Finset.card_biUnion_le
          _ = s * U.card - s * p := hsum_eq
      have hs_ge2 : 2 ≤ s := by
        by_contra hlt
        have hs1 : s = 1 := by omega
        rw [hs1] at hU_lb
        omega
      have hU_ge : s * p ≤ (s - 1) * U.card := by
        have h1 : U.card + s * p ≤ s * U.card := by
          have : s * p ≤ s * U.card := Nat.mul_le_mul_left s hpU
          omega
        have h2 : s * U.card - U.card = (s - 1) * U.card := by
          rw [Nat.sub_mul, one_mul]
        omega
      have hunion_eq : (E.biUnion id).card = U.card + s * tail := by
        let corePart : Finset (Fin n) := U.map coreEmb
        let tailPart : Finset (Fin n) := idxs.biUnion tailSet
        have hpart : E.biUnion id = corePart ∪ tailPart := by
          ext x
          simp only [Finset.mem_biUnion, id_eq, hE_eq, Finset.mem_image, Finset.mem_union,
            corePart, tailPart, edge, Finset.mem_map, U]
          constructor
          · rintro ⟨_, ⟨i, hi, rfl⟩, hx⟩
            simp only [Finset.mem_union, Finset.mem_map] at hx
            rcases hx with ⟨a, ha, rfl⟩ | hx
            · exact Or.inl ⟨a, ⟨i, hi, ha⟩, rfl⟩
            · exact Or.inr ⟨i, hi, hx⟩
          · rintro (⟨a, ⟨i, hi, ha⟩, rfl⟩ | ⟨i, hi, hx⟩)
            · exact ⟨edge i, ⟨i, hi, rfl⟩, Finset.mem_union_left _ (Finset.mem_map_of_mem _ ha)⟩
            · exact ⟨edge i, ⟨i, hi, rfl⟩, Finset.mem_union_right _ hx⟩
        have hdisj : Disjoint corePart tailPart := by
          refine Finset.disjoint_left.mpr fun x hxc hxt ↦ ?_
          rcases Finset.mem_map.mp hxc with ⟨a, _, rfl⟩
          rcases Finset.mem_biUnion.mp hxt with ⟨j, _, hxj⟩
          have h1 := (Finset.mem_filter.mp hxj).2.1
          have h2 : (coreEmb a).val = a.val := by simp [coreEmb]
          have h3 : a.val < m := a.isLt
          omega
        have htail_sum : tailPart.card = s * tail := by
          rw [Finset.card_biUnion (fun i _ j _ hij ↦ htail_disj i j hij)]
          simp [htail_card, s]
        rw [hpart, Finset.card_union_of_disjoint hdisj, Finset.card_map, htail_sum]
      have hge := hcond s U.card hs_ge2 hU_le_m hpU hU_ge
      rw [hunion_eq] at hcard
      dsimp [tail] at hcard
      omega
  refine le_localTransversalBound_of_witness H hu hl ?_
  intro b' hb' ⟨S, hSb, hShit⟩
  have hS_le : S.card ≤ k := by omega
  have hpick : ∀ i : Fin numEdges, ∃ a : Fin m, a ∈ AList.get i := fun i ↦
    Finset.card_pos.mp (by rw [hget_card i]; omega)
  choose pickCore hpick_mem using hpick
  let toCore (x : Fin n) : Fin m :=
    if hx : x.val < m then ⟨x.val, hx⟩
    else if hidx : (x.val - m) / tail < numEdges then
      pickCore ⟨(x.val - m) / tail, hidx⟩
    else ⟨0, by omega⟩
  let T : Finset (Fin m) := S.image toCore
  have hT_le : T.card ≤ k := Finset.card_image_le.trans hS_le
  have hrem : p ≤ (Finset.univ \ T).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ, Fintype.card_fin]
    dsimp [m]; omega
  obtain ⟨A, hAsub, hAcard⟩ := Finset.exists_subset_card_eq hrem
  have hA_mem : A ∈ AList :=
    Finset.mem_toList.mpr (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ A, hAcard⟩)
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hA_mem
  obtain ⟨x, hxS, hxe⟩ := hShit (edge i) (Finset.mem_image_of_mem edge (Finset.mem_univ i))
  rcases Finset.mem_union.mp hxe with hxc | hxt
  · rcases Finset.mem_map.mp hxc with ⟨a, ha, rfl⟩
    have hlt : (coreEmb a).val < m := by simp [coreEmb]
    have hto : toCore (coreEmb a) = a := by
      simp only [toCore, hlt, ↓reduceDIte]
      exact Fin.ext (by simp [coreEmb])
    have haT : a ∈ T := hto ▸ Finset.mem_image_of_mem toCore hxS
    rw [hi] at ha
    exact (Finset.mem_sdiff.mp (hAsub ha)).2 haT
  · have h1 := (Finset.mem_filter.mp hxt).2.1
    have h2 := (Finset.mem_filter.mp hxt).2.2
    have ht_pos : 0 < tail := by
      by_contra h0
      have ht0 : tail = 0 := by omega
      rw [ht0] at h1 h2; omega
    have hdiv : (x.val - m) / tail = i.val := by
      have ha : i.val * tail ≤ x.val - m := by omega
      have hb : x.val - m < (i.val + 1) * tail := by
        have : (i.val + 1) * tail = i.val * tail + tail := by ring
        omega
      exact Nat.div_eq_of_lt_le ha hb
    have hge : ¬ x.val < m := by omega
    have hidx_lt : (x.val - m) / tail < numEdges := by rw [hdiv]; exact i.isLt
    have hidx_eq : (⟨(x.val - m) / tail, hidx_lt⟩ : Fin numEdges) = i := Fin.ext hdiv
    have hto : toCore x = pickCore i := by
      simp only [toCore, hge, ↓reduceDIte, hidx_lt, hidx_eq]
    have hmemA : toCore x ∈ A := by
      rw [hto, ← hi]; exact hpick_mem i
    have hmemT : toCore x ∈ T := Finset.mem_image_of_mem toCore hxS
    exact (Finset.mem_sdiff.mp (hAsub hmemA)).2 hmemT

/-- The Erdős–Hajnal–Tuza lower bound `⌊3r / 16⌋ + 1 ≤ localTransversalBound r (3r - 3) 1`
for all `r ≥ 3`, obtained from `K_{3c+1}^{(2c+1)}` with pairwise disjoint tails at
`c = ⌊3r / 16⌋` for `r ≥ 6` and a single `r`-edge for `3 ≤ r ≤ 5`. -/
theorem localTransversalBound_ge_div_sixteen_add_one {r : ℕ} (hr : 3 ≤ r) :
    (((3 * r) / 16 + 1 : ℕ) : ℕ∞) ≤ localTransversalBound r (3 * r - 3) 1 := by
  by_cases hr6 : 6 ≤ r
  · let c := (3 * r) / 16
    have hc : 1 ≤ c := by dsimp [c]; omega
    have hrc : 5 * c + 1 + (c - 1) / 3 ≤ r := by dsimp [c]; omega
    refine complete_core_lower_bound (k := c) (p := 2 * c + 1) hc (by omega) (by omega) ?_
    intro s u hs hu hpU hge
    have hs_cases : s = 2 ∨ s = 3 ∨ s = 4 ∨ 5 ≤ s := by omega
    rcases hs_cases with rfl | rfl | rfl | hs5
    · omega
    · omega
    · omega
    · have h5t : 5 * (r - (2 * c + 1)) ≤ s * (r - (2 * c + 1)) :=
        Nat.mul_le_mul_right _ hs5
      omega
  · have hval : (3 * r) / 16 + 1 = 1 := by omega
    rw [hval]
    refine le_iInf₂ fun b hb ↦ ?_
    by_contra hlt
    have hb0 : b = 0 := Nat.lt_one_iff.mp (by exact_mod_cast lt_of_not_ge hlt)
    subst hb0
    let H : Finset (Finset (Fin r)) := {Finset.univ}
    have hu : H.IsUniform r := fun e he ↦ by rw [Finset.mem_singleton.mp he]; simp
    have hl : ∀ S : Finset (Fin r), S.card ≤ 3 * r - 3 →
        (H.hypergraphInduce S : Set (Finset (Fin r))).HasFiniteTransversal 1 := by
      rw [locallyBounded_one_iff]
      intro E hEH _ _
      obtain ⟨x, hx⟩ := Finset.card_pos.mp
        (by simp; omega : 0 < (Finset.univ : Finset (Fin r)).card)
      exact ⟨x, fun e he ↦ by rw [Finset.mem_singleton.mp (hEH he)]; exact hx⟩
    obtain ⟨S, hS0, hShit⟩ := hb r H hu hl
    obtain ⟨x, hxS, _⟩ := hShit Finset.univ (by simp [H])
    rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hS0)] at hxS
    exact (Finset.notMem_empty x hxS).elim

/-- Master two-parameter upper bound theorem:
for all `r ≥ 3`, `k ≥ 1`, and `v ≥ 3 * r - 3`, if
`(j + 2) * r ≤ (j ^ 2 + j - 1) * k + v + j + 1` for every `j ≥ 2`,
then `localTransversalBound r v 1 ≤ k`. -/
theorem localTransversalBound_le_of_master {r v k : ℕ} (hr : 3 ≤ r) (hk : 1 ≤ k)
    (hv : 3 * r - 3 ≤ v)
    (hmaster : ∀ j : ℕ, 2 ≤ j → (j + 2) * r ≤ (j ^ 2 + j - 1) * k + v + j + 1) :
    localTransversalBound r v 1 ≤ (k : ℕ∞) := by
  refine iInf₂_le_of_le k ?_ le_rfl
  intro n H hu hl
  by_contra hno
  have hH_card_ge2 : 2 ≤ H.card := by
    by_contra hlt
    have hcases : H.card = 0 ∨ H.card = 1 := by omega
    rcases hcases with h0 | h1
    · rw [Finset.card_eq_zero.mp h0] at hno
      exact hno ⟨∅, by simp, fun e he ↦ by simp at he⟩
    · obtain ⟨e₀, he₀⟩ := Finset.card_eq_one.mp h1
      have hce : e₀.card = r := hu e₀ (by rw [he₀]; simp)
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < e₀.card)
      exact hno ⟨{x}, by simp [hk], fun e he ↦ by
        simp only [he₀, Finset.coe_singleton, Set.mem_singleton_iff] at he
        exact ⟨x, Finset.mem_singleton_self x, he ▸ hx⟩⟩
  let pairs : Finset (Finset (Fin n) × Finset (Fin n)) :=
    (H ×ˢ H).filter fun p ↦ p.1 ≠ p.2
  have hpairs_ne : pairs.Nonempty := by
    obtain ⟨e₁, he₁, e₂, he₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < H.card)
    exact ⟨(e₁, e₂), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨he₁, he₂⟩, hne⟩⟩
  obtain ⟨⟨e₁, e₂⟩, hpair_mem, hpair_min⟩ :=
    pairs.exists_min_image (fun p ↦ (p.1 ∩ p.2).card) hpairs_ne
  obtain ⟨hprod, hne12⟩ := Finset.mem_filter.mp hpair_mem
  obtain ⟨he₁, he₂⟩ := Finset.mem_product.mp hprod
  let I := e₁ ∩ e₂
  let m := I.card
  have hm_ge : k + 1 ≤ m := inter_card_gt_of_no_transversal hr hu hl hv hno he₁ he₂
  have hm_le_r : m ≤ r := (Finset.card_le_card Finset.inter_subset_left).trans (hu e₁ he₁).le
  let j := (m + k - 1) / k
  have hj_ge2 : 2 ≤ j := by
    have : 2 * k ≤ m + k - 1 := by omega
    exact (Nat.le_div_iff_mul_le (by omega)).mpr this
  have hjt_ge_m : m ≤ j * k := by
    have h1 := Nat.div_add_mod (m + k - 1) k
    have h2 := Nat.mod_lt (m + k - 1) (by omega : 0 < k)
    have h3 : (m + k - 1) / k * k = k * ((m + k - 1) / k) := mul_comm _ _
    dsimp [j]; omega
  have hjm_lb : (j - 1) * k + 1 ≤ m := by
    have h1 : j * k ≤ m + k - 1 := Nat.div_mul_le_self (m + k - 1) k
    have h2 : (j - 1) * k + k = j * k := by
      calc (j - 1) * k + k = (j - 1 + 1) * k := by ring
        _ = j * k := by rw [Nat.sub_add_cancel (by omega : 1 ≤ j)]
    omega
  let IList := I.toList
  have hIL_len : IList.length = m := Finset.length_toList I
  have hIL_nd : IList.Nodup := Finset.nodup_toList I
  let start (l : Fin j) : ℕ := min (l.val * k) (m - k)
  let T (l : Fin j) : Finset (Fin n) := ((IList.drop (start l)).take k).toFinset
  have hT_sub : ∀ l : Fin j, T l ⊆ I := by
    intro l x hx
    have hx1 : x ∈ (IList.drop (start l)).take k := List.mem_toFinset.mp hx
    have hx2 : x ∈ IList.drop (start l) := List.mem_of_mem_take hx1
    have hx3 : x ∈ IList := List.mem_of_mem_drop hx2
    exact Finset.mem_toList.mp hx3
  have hT_card : ∀ l : Fin j, (T l).card = k := by
    intro l
    have hs_le : start l + k ≤ IList.length := by dsimp [start]; rw [hIL_len]; omega
    have hnd : ((IList.drop (start l)).take k).Nodup := hIL_nd.drop.take
    rw [List.toFinset_card_of_nodup hnd, List.length_take, List.length_drop]
    omega
  have hT_cover : ∀ x ∈ I, ∃ l : Fin j, x ∈ T l := by
    intro x hx
    obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem (Finset.mem_toList.mpr hx)
    rw [hIL_len] at hidx_lt
    let lval := min (idx / k) (j - 1)
    let l : Fin j := ⟨lval, by omega⟩
    have hrange : start l ≤ idx ∧ idx < start l + k := by
      dsimp [start, l, lval]
      by_cases hlast : idx / k ≤ j - 1
      · have hmin1 : min (idx / k) (j - 1) = idx / k := min_eq_left hlast
        rw [hmin1]
        have hdm := Nat.div_add_mod idx k
        have hmod := Nat.mod_lt idx (by omega : 0 < k)
        have hle1 : idx / k * k ≤ idx := by rw [mul_comm]; omega
        have hlt1 : idx < idx / k * k + k := by rw [mul_comm]; omega
        have hmin2 : min (idx / k * k) (m - k) ≤ idx := (min_le_left _ _).trans hle1
        constructor
        · exact hmin2
        · by_cases hcmp : idx / k * k ≤ m - k
          · rw [min_eq_left hcmp]; exact hlt1
          · rw [min_eq_right (le_of_not_ge hcmp)]; omega
      · have hmin1 : min (idx / k) (j - 1) = j - 1 := min_eq_right (le_of_not_ge hlast)
        rw [hmin1]
        have hbig : m - k ≤ (j - 1) * k := by
          have h2 : (j - 1) * k + k = j * k := by
            calc (j - 1) * k + k = (j - 1 + 1) * k := by ring
              _ = j * k := by rw [Nat.sub_add_cancel (by omega : 1 ≤ j)]
          omega
        rw [min_eq_right hbig]
        have : j * k ≤ idx := by
          have hq : j ≤ idx / k := by omega
          have hdm := Nat.div_mul_le_self idx k
          have hmul : j * k ≤ idx / k * k := Nat.mul_le_mul_right k hq
          exact hmul.trans hdm
        omega
    refine ⟨l, List.mem_toFinset.mpr ?_⟩
    have hlen_drop : (IList.drop (start l)).length = m - start l := by
      rw [List.length_drop, hIL_len]
    have hlen_take : ((IList.drop (start l)).take k).length = k := by
      rw [List.length_take, hlen_drop]
      have hs : start l ≤ m - k := min_le_right _ _
      exact min_eq_left (by omega)
    have hoff_lt : idx - start l < ((IList.drop (start l)).take k).length := by
      rw [hlen_take]; omega
    have hget : ((IList.drop (start l)).take k)[idx - start l]'hoff_lt = x := by
      rw [List.getElem_take, List.getElem_drop]
      have heq_idx : start l + (idx - start l) = idx := by omega
      simpa [heq_idx] using hidx_eq
    exact hget ▸ List.getElem_mem hoff_lt
  have hF_ex : ∀ l : Fin j, ∃ f ∈ H, Disjoint (T l) f := by
    intro l
    by_contra hnone
    push Not at hnone
    apply hno
    refine ⟨T l, (hT_card l).le, fun e he ↦ ?_⟩
    obtain ⟨x, hxT, hxe⟩ := Finset.not_disjoint_iff.mp (hnone e he)
    exact ⟨x, hxT, hxe⟩
  choose F hF_mem hF_disj using hF_ex
  have hF_ne1 : ∀ l : Fin j, F l ≠ e₁ := by
    intro l heq
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [hT_card l]; omega : 0 < (T l).card)
    exact Finset.disjoint_left.mp (hF_disj l) hx (heq ▸ (Finset.mem_inter.mp (hT_sub l hx)).1)
  have hF_ne2 : ∀ l : Fin j, F l ≠ e₂ := by
    intro l heq
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [hT_card l]; omega : 0 < (T l).card)
    exact Finset.disjoint_left.mp (hF_disj l) hx (heq ▸ (Finset.mem_inter.mp (hT_sub l hx)).2)
  have hF_out_le : ∀ l : Fin j, m + k ≤ r ∧ (F l \ (e₁ ∪ e₂)).card ≤ r - m - k := by
    intro l
    have h1 : m ≤ (F l ∩ e₁).card := by
      have hm_mem : (F l, e₁) ∈ pairs :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hF_mem l, he₁⟩, hF_ne1 l⟩
      exact hpair_min _ hm_mem
    have h2 : m ≤ (F l ∩ e₂).card := by
      have hm_mem : (F l, e₂) ∈ pairs :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hF_mem l, he₂⟩, hF_ne2 l⟩
      exact hpair_min _ hm_mem
    have h12 : (F l ∩ I).card ≤ m - k := by
      have hsub : F l ∩ I ⊆ I \ T l := by
        intro x hx
        rcases Finset.mem_inter.mp hx with ⟨hxF, hxI⟩
        exact Finset.mem_sdiff.mpr ⟨hxI, fun hxT ↦ Finset.disjoint_left.mp (hF_disj l) hxT hxF⟩
      calc (F l ∩ I).card ≤ (I \ T l).card := Finset.card_le_card hsub
        _ = m - k := by rw [Finset.card_sdiff_of_subset (hT_sub l), hT_card l]
    have hinc : (F l ∩ (e₁ ∪ e₂)).card + (F l ∩ I).card = (F l ∩ e₁).card + (F l ∩ e₂).card := by
      have hu_eq : F l ∩ (e₁ ∪ e₂) = (F l ∩ e₁) ∪ (F l ∩ e₂) := Finset.inter_union_distrib_left _ _ _
      have hi_eq : F l ∩ I = (F l ∩ e₁) ∩ (F l ∩ e₂) := by
        ext x; simp [I, and_left_comm]
      rw [hu_eq, hi_eq, Finset.card_union_add_card_inter]
    have hsplit : (F l \ (e₁ ∪ e₂)).card + (F l ∩ (e₁ ∪ e₂)).card = r := by
      rw [Finset.card_sdiff_add_card_inter, hu (F l) (hF_mem l)]
    have hmk_le_r : m + k ≤ r := by omega
    exact ⟨hmk_le_r, by omega⟩
  let E : Finset (Finset (Fin n)) := insert e₁ (insert e₂ (Finset.univ.image F))
  have hEH : E ⊆ H := by
    intro e he
    simp only [E, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at he
    rcases he with rfl | rfl | ⟨l, rfl⟩
    · exact he₁
    · exact he₂
    · exact hF_mem l
  have hE_ne : E.Nonempty := ⟨e₁, Finset.mem_insert_self _ _⟩
  have hE_no : ∀ x : Fin n, ¬ ∀ e ∈ E, x ∈ e := by
    intro x hx
    have hxI : x ∈ I := Finset.mem_inter.mpr
      ⟨hx e₁ (Finset.mem_insert_self _ _),
       hx e₂ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))⟩
    obtain ⟨l, hlT⟩ := hT_cover x hxI
    have hxF : x ∈ F l := hx (F l) (Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem F (Finset.mem_univ l))))
    exact Finset.disjoint_left.mp (hF_disj l) hlT hxF
  have hunion_gt : v + 1 ≤ (E.biUnion id).card := union_card_gt_of_empty_inter hl hEH hE_ne hE_no
  have hpart : E.biUnion id ⊆ (e₁ ∪ e₂) ∪ Finset.univ.biUnion (fun l : Fin j ↦ F l \ (e₁ ∪ e₂)) := by
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨e, he, hxe⟩
    by_cases hx12 : x ∈ e₁ ∪ e₂
    · exact Finset.mem_union_left _ hx12
    · refine Finset.mem_union_right _ ?_
      simp only [E, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at he
      rcases he with rfl | rfl | ⟨l, rfl⟩
      · exact (hx12 (Finset.mem_union_left _ hxe)).elim
      · exact (hx12 (Finset.mem_union_right _ hxe)).elim
      · exact Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ l, Finset.mem_sdiff.mpr ⟨hxe, hx12⟩⟩
  have h12_card : (e₁ ∪ e₂).card = 2 * r - m := by
    have := Finset.card_union_add_card_inter e₁ e₂
    rw [hu e₁ he₁, hu e₂ he₂] at this
    dsimp [m, I] at this ⊢; omega
  have htail_sum : (Finset.univ.biUnion (fun l : Fin j ↦ F l \ (e₁ ∪ e₂))).card ≤ j * (r - m - k) := by
    calc (Finset.univ.biUnion (fun l : Fin j ↦ F l \ (e₁ ∪ e₂))).card
        ≤ ∑ l : Fin j, (F l \ (e₁ ∪ e₂)).card := Finset.card_biUnion_le
      _ ≤ ∑ _l : Fin j, (r - m - k) := Finset.sum_le_sum fun l _ ↦ (hF_out_le l).2
      _ = j * (r - m - k) := by simp
  have hmk_le_r : m + k ≤ r := (hF_out_le ⟨0, by omega⟩).1
  have hupper_m : (E.biUnion id).card + (j + 1) * m + j * k ≤ (j + 2) * r := by
    have hle1 : (E.biUnion id).card ≤ (e₁ ∪ e₂).card + j * (r - m - k) :=
      (Finset.card_le_card hpart).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_left htail_sum _))
    rw [h12_card] at hle1
    zify [show m ≤ 2 * r by omega, show m ≤ r by omega, show k ≤ r - m by omega] at hle1 ⊢
    nlinarith
  have hm_z : ((j - 1) * k + 1 : ℕ) ≤ m := hjm_lb
  have hbound : (j + 2) * r ≤ (j ^ 2 + j - 1) * k + v + j + 1 := hmaster j hj_ge2
  zify [show 1 ≤ j by omega, show 1 ≤ j ^ 2 + j by nlinarith] at hupper_m hm_z hbound hunion_gt
  nlinarith

/-- The Erdős–Hajnal–Tuza upper bound `localTransversalBound r (3r - 3) 1 ≤ ⌈r / 5⌉`
for all `r ≥ 3`. -/
theorem localTransversalBound_le_add_four_div_five {r : ℕ} (hr : 3 ≤ r) :
    localTransversalBound r (3 * r - 3) 1 ≤ (((r + 4) / 5 : ℕ) : ℕ∞) := by
  let k := (r + 4) / 5
  have hk_pos : 1 ≤ k := by dsimp [k]; omega
  have hr_le : r ≤ 5 * k := by dsimp [k]; omega
  refine localTransversalBound_le_of_master hr hk_pos le_rfl ?_
  intro j hj
  have hsq : (0 : ℤ) ≤ ((j : ℤ) - 2) ^ 2 * (k : ℤ) := by positivity
  change (j + 2) * r ≤ (j ^ 2 + j - 1) * k + (3 * r - 3) + j + 1
  zify [show 3 ≤ 3 * r by omega, show 1 ≤ j ^ 2 + j by nlinarith] at hr_le ⊢
  nlinarith

end LocalTransversalBounds

end Hypergraph
