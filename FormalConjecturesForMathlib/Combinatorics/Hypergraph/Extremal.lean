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

end Hypergraph
