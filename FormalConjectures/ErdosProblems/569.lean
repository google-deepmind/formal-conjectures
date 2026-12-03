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
# Erdős Problem 569

*References:*
- [erdosproblems.com/569](https://www.erdosproblems.com/569)
- [EFRS93] Erdős, Paul and Faudree, R. J. and Rousseau, C. C. and Schelp, R. H., Ramsey size linear
  graphs. Combin. Probab. Comput. (1993), 389-399.
-/

@[expose] public section

namespace Erdos569Proof


/- === Module1_PathsChromatic.lean === -/

section

/- ### Section 1: Coloring and Chromatic Number Helpers -/

/-- A proper `c`-coloring of `H` using colors in `Fin c`. -/
private def IsColorable {W : Type*} (H : SimpleGraph W) (c : ℕ) : Prop :=
  ∃ f : W → Fin c, ∀ u v, H.Adj u v → f u ≠ f v

/-- Minimum number of colors needed to properly color a finite simple graph. -/
private noncomputable def chi {W : Type*} [Fintype W] (H : SimpleGraph W) : ℕ := by
  classical
  exact Nat.find (show ∃ c, IsColorable H c from
    ⟨Fintype.card W, Fintype.equivFin W, fun u v h heq =>
      H.ne_of_adj h ((Fintype.equivFin W).injective heq)⟩)

@[category API, AMS 5]
private lemma chi_colorable {W : Type*} [Fintype W] (H : SimpleGraph W) :
    IsColorable H (chi H) := by
  classical
  unfold chi
  exact Nat.find_spec (show ∃ c, IsColorable H c from
    ⟨Fintype.card W, Fintype.equivFin W, fun u v h heq =>
      H.ne_of_adj h ((Fintype.equivFin W).injective heq)⟩)

@[category API, AMS 5]
private lemma not_isColorable_of_lt_chi {W : Type*} [Fintype W] (H : SimpleGraph W)
    {c : ℕ} (hc : c < chi H) : ¬ IsColorable H c := by
  classical
  unfold chi at hc
  exact Nat.find_min _ hc

@[category API, AMS 5]
private lemma chi_le_card {W : Type*} [Fintype W] (H : SimpleGraph W) :
    chi H ≤ Fintype.card W := by
  classical
  unfold chi
  exact Nat.find_min' _
    ⟨Fintype.equivFin W, fun u v h heq =>
      H.ne_of_adj h ((Fintype.equivFin W).injective heq)⟩

@[category API, AMS 5]
private lemma two_le_chi_of_edge {W : Type*} [Fintype W] (H : SimpleGraph W)
    (hm : 1 ≤ H.edgeSet.ncard) : 2 ≤ chi H := by
  have hne : H.edgeSet.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  obtain ⟨e, he⟩ := hne
  induction e using Sym2.ind with
  | _ u v =>
    have hadj : H.Adj u v := he
    by_contra hlt
    push Not at hlt
    obtain ⟨f, hf⟩ := chi_colorable H
    have hneq : f u ≠ f v := hf u v hadj
    have hu : (f u).val < chi H := (f u).isLt
    have hv : (f v).val < chi H := (f v).isLt
    exact hneq (Fin.ext (by omega))

/- ### Section 2: Cycle and Path Containment Builders -/

@[category API, AMS 5]
private theorem cycleGraph_isContained_of_cycle {V : Type*} {G : SimpleGraph V}
    {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (f : Fin ℓ → V) (hinj : Function.Injective f)
    (hadj : ∀ i : Fin ℓ, G.Adj (f i) (f ⟨(i.1 + 1) % ℓ, Nat.mod_lt _ (by omega)⟩)) :
    (SimpleGraph.cycleGraph ℓ).IsContained G := by
  obtain ⟨n, rfl⟩ : ∃ n, ℓ = n + 2 := ⟨ℓ - 2, by omega⟩
  refine ⟨⟨⟨f, ?_⟩, hinj⟩⟩
  intro a b hab
  rw [SimpleGraph.cycleGraph_adj] at hab
  rcases hab with h | h
  · have ha : a = b + 1 := eq_add_of_sub_eq' h
    have ha' : a = ⟨(b.1 + 1) % (n + 2), Nat.mod_lt _ (by omega)⟩ := by
      apply Fin.ext
      rw [ha, Fin.val_add]
      have h1 : (1 : Fin (n + 2)).val = 1 := by
        rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
      rw [h1]
    rw [ha']
    exact (G.adj_comm _ _).mp (hadj b)
  · have hb : b = a + 1 := eq_add_of_sub_eq' h
    have hb' : b = ⟨(a.1 + 1) % (n + 2), Nat.mod_lt _ (by omega)⟩ := by
      apply Fin.ext
      rw [hb, Fin.val_add]
      have h1 : (1 : Fin (n + 2)).val = 1 := by
        rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
      rw [h1]
    rw [hb']
    exact hadj a

@[category API, AMS 5]
private theorem pathGraph_isContained_of_path {V : Type*} {G : SimpleGraph V}
    {s : ℕ} (f : Fin s → V) (hinj : Function.Injective f)
    (hadj : ∀ i : ℕ, (hi : i + 1 < s) → G.Adj (f ⟨i, by omega⟩) (f ⟨i + 1, hi⟩)) :
    (SimpleGraph.pathGraph s).IsContained G := by
  refine ⟨⟨⟨f, ?_⟩, hinj⟩⟩
  intro a b hab
  rw [SimpleGraph.pathGraph_adj] at hab
  rcases hab with h | h
  · have hi : a.1 + 1 < s := by omega
    have h1 := hadj a.1 hi
    have ha : (⟨a.1, by omega⟩ : Fin s) = a := Fin.ext rfl
    have hb : (⟨a.1 + 1, hi⟩ : Fin s) = b := Fin.ext h
    rwa [ha, hb] at h1
  · have hi : b.1 + 1 < s := by omega
    have h1 := (G.adj_comm _ _).mp (hadj b.1 hi)
    have hb : (⟨b.1, by omega⟩ : Fin s) = b := Fin.ext rfl
    have ha : (⟨b.1 + 1, hi⟩ : Fin s) = a := Fin.ext h
    rwa [ha, hb] at h1

/- ### Section 3: Häggkvist (1989) Path vs Complete Bipartite -/

@[category API, AMS 5]
private lemma pathGraph_isContained_of_list {V : Type*} {G : SimpleGraph V}
    {P : List V} {s : ℕ} (hs : s ≤ P.length)
    (hnodup : P.Nodup) (hchain : P.IsChain G.Adj) :
    (SimpleGraph.pathGraph s).IsContained G := by
  refine pathGraph_isContained_of_path (fun i : Fin s => P[i.1]'(by omega)) ?_ ?_
  · intro i j hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp hij)
  · intro i hi
    exact List.isChain_iff_getElem.mp hchain i (by omega)

@[category API, AMS 5]
private theorem haggkvist_path_bipartite {V : Type*} [Fintype V] [DecidableEq V]
    (C : SimpleGraph V) {s a b : ℕ} (hs : 2 ≤ s) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hcard : a + b + s - 2 ≤ Fintype.card V) :
    (SimpleGraph.pathGraph s).IsContained C ∨
    ∃ A B : Finset V, Disjoint A B ∧ A.card = a ∧ B.card = b ∧
      ∀ u ∈ A, ∀ v ∈ B, Cᶜ.Adj u v := by
  classical
  by_cases hpath : (SimpleGraph.pathGraph s).IsContained C
  · exact Or.inl hpath
  · right
    have hstep :
        ∀ m : ℕ, ∀ (A B : Finset V) (P : List V),
          2 * B.card + P.length = m →
          P.Nodup →
          Disjoint A B →
          (∀ x ∈ P, x ∉ A) →
          (∀ x ∈ P, x ∉ B) →
          A.card + P.length + B.card = Fintype.card V →
          P.IsChain C.Adj →
          (∀ u ∈ A, ∀ v ∈ B, ¬ C.Adj u v) →
          A.card < a →
          ∃ A' B' : Finset V, Disjoint A' B' ∧ A'.card = a ∧ B'.card = b ∧
            ∀ u ∈ A', ∀ v ∈ B', Cᶜ.Adj u v := by
      intro m
      induction m using Nat.strong_induction_on with
      | h m ih =>
        intro A B P hm hNodup hAB hAP hBP hPart hChain hNoEdge hAlt
        cases P with
        | nil =>
          have hBpos : 0 < B.card := by
            simp only [List.length_nil] at hPart
            omega
          obtain ⟨v, hvB⟩ := Finset.card_pos.mp hBpos
          have hvA : v ∉ A := Finset.disjoint_right.mp hAB hvB
          have hBcard : (B.erase v).card = B.card - 1 := Finset.card_erase_of_mem hvB
          refine ih (2 * (B.erase v).card + [v].length) ?_ A (B.erase v) [v] rfl
            (List.nodup_singleton v)
            (hAB.mono_right (Finset.erase_subset v B))
            (by intro x hx; rw [List.mem_singleton] at hx; subst hx; exact hvA)
            (by intro x hx; rw [List.mem_singleton] at hx; subst hx; exact Finset.notMem_erase _ B)
            (by simp only [List.length_nil] at hPart; simp only [List.length_singleton]; omega)
            (List.isChain_singleton v)
            (fun u hu w hw => hNoEdge u hu w (Finset.mem_of_mem_erase hw))
            hAlt
          simp only [List.length_nil] at hm
          simp only [List.length_singleton]
          omega
        | cons u rest =>
          have hPlen : (u :: rest).length ≤ s - 1 := by
            by_contra hgt
            push Not at hgt
            exact hpath (pathGraph_isContained_of_list (by omega) hNodup hChain)
          by_cases hnbr : ∃ w ∈ B, C.Adj u w
          · obtain ⟨w, hwB, huw⟩ := hnbr
            have hwA : w ∉ A := Finset.disjoint_right.mp hAB hwB
            have hwP : w ∉ u :: rest := fun h => hBP w h hwB
            have hBcard : (B.erase w).card = B.card - 1 := Finset.card_erase_of_mem hwB
            have hBpos : 1 ≤ B.card := Finset.one_le_card.mpr ⟨w, hwB⟩
            refine ih (2 * (B.erase w).card + (w :: u :: rest).length) ?_ A (B.erase w) (w :: u :: rest) rfl
              (List.nodup_cons.mpr ⟨hwP, hNodup⟩)
              (hAB.mono_right (Finset.erase_subset w B))
              (by
                intro x hx
                rcases List.mem_cons.mp hx with rfl | hx'
                · exact hwA
                · exact hAP x hx')
              (by
                intro x hx
                rcases List.mem_cons.mp hx with rfl | hx'
                · exact Finset.notMem_erase _ B
                · exact fun hmem => hBP x hx' (Finset.mem_of_mem_erase hmem))
              (by simp only [List.length_cons] at hPart ⊢; omega)
              (List.isChain_cons_cons.mpr ⟨(C.adj_comm _ _).mp huw, hChain⟩)
              (fun x hx y hy => hNoEdge x hx y (Finset.mem_of_mem_erase hy))
              hAlt
            simp only [List.length_cons] at hm ⊢
            omega
          · push Not at hnbr
            have huA : u ∉ A := hAP u List.mem_cons_self
            have huB : u ∉ B := hBP u List.mem_cons_self
            have hA'card : (insert u A).card = A.card + 1 := Finset.card_insert_of_notMem huA
            have hA'B : Disjoint (insert u A) B := Finset.disjoint_insert_left.mpr ⟨huB, hAB⟩
            have hA'NoEdge : ∀ x ∈ insert u A, ∀ v ∈ B, ¬ C.Adj x v := by
              intro x hx v hv
              rcases Finset.mem_insert.mp hx with rfl | hxA
              · exact hnbr v hv
              · exact hNoEdge x hxA v hv
            by_cases hAeq : (insert u A).card = a
            · have hbB : b ≤ B.card := by
                simp only [List.length_cons] at hPart hPlen
                omega
              obtain ⟨B', hB'sub, hB'card⟩ := Finset.exists_subset_card_eq hbB
              refine ⟨insert u A, B', hA'B.mono_right hB'sub, hAeq, hB'card, ?_⟩
              intro x hx y hy
              have hne : x ≠ y := fun hxy =>
                Finset.disjoint_left.mp (hA'B.mono_right hB'sub) hx (hxy ▸ hy)
              exact ⟨hne, hA'NoEdge x hx y (hB'sub hy)⟩
            · have hA'lt : (insert u A).card < a := by omega
              have hrestNodup : rest.Nodup := (List.nodup_cons.mp hNodup).2
              have huRest : u ∉ rest := (List.nodup_cons.mp hNodup).1
              have hrestChain : rest.IsChain C.Adj := hChain.tail
              refine ih (2 * B.card + rest.length) ?_ (insert u A) B rest rfl
                hrestNodup hA'B
                (by
                  intro x hx
                  rw [Finset.mem_insert]
                  push Not
                  exact ⟨fun hxu => huRest (hxu ▸ hx), hAP x (List.mem_cons_of_mem u hx)⟩)
                (fun x hx => hBP x (List.mem_cons_of_mem u hx))
                (by simp only [List.length_cons] at hPart; omega)
                hrestChain hA'NoEdge hA'lt
              simp only [List.length_cons] at hm
              omega
    exact hstep (2 * (Finset.univ : Finset V).card + 0) ∅ Finset.univ []
      (by simp)
      List.nodup_nil
      (Finset.disjoint_empty_left _)
      (by simp)
      (by simp)
      (by simp)
      List.isChain_nil
      (by simp)
      (by simp; omega)

/- ### Section 4: Cambie–Freschi Lemma 3 and Corollaries -/

@[category API, AMS 5]
private theorem ramsey_path_of_colorable {V W : Type*} [Fintype V] [Fintype W]
    (C : SimpleGraph V) (H : SimpleGraph W)
    {s t : ℕ} (hs : 2 ≤ s) (ht : 1 ≤ t) (hcol : IsColorable H t)
    (hcard : Fintype.card W + (s - 2) * (t - 1) ≤ Fintype.card V) :
    (SimpleGraph.pathGraph s).IsContained C ∨ H.IsContained Cᶜ := by
  obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
  clear ht
  induction k generalizing V W with
  | zero =>
    right
    obtain ⟨f, hf⟩ := hcol
    have hno : ∀ u v, ¬ H.Adj u v := fun u v hadj =>
      hf u v hadj (Fin.ext (by omega))
    have hle : Fintype.card W ≤ Fintype.card V := by
      simp only [Nat.add_sub_cancel, mul_zero, add_zero] at hcard
      exact hcard
    let e : W → V := fun w =>
      (Fintype.equivFin V).symm ⟨(Fintype.equivFin W w).1,
        lt_of_lt_of_le (Fintype.equivFin W w).2 hle⟩
    have hinj : Function.Injective e := by
      intro w₁ w₂ h
      have h1 := (Fintype.equivFin V).symm.injective h
      have h2 : (Fintype.equivFin W w₁).1 = (Fintype.equivFin W w₂).1 :=
        Fin.mk.inj h1
      exact (Fintype.equivFin W).injective (Fin.ext h2)
    exact ⟨⟨⟨e, fun {u v} hadj => absurd hadj (hno u v)⟩, hinj⟩⟩
  | succ k ih =>
    classical
    obtain ⟨col, hcol⟩ := hcol
    let W₁ : Finset W := Finset.univ.filter (fun w => col w = ⟨k + 1, by omega⟩)
    let W₂ : Finset W := Finset.univ.filter (fun w => col w ≠ ⟨k + 1, by omega⟩)
    have hWsum : W₁.card + W₂.card = Fintype.card W := by
      have hdisj : Disjoint W₁ W₂ := by
        rw [Finset.disjoint_left]
        intro w hw₁ hw₂
        rw [Finset.mem_filter] at hw₁ hw₂
        exact hw₂.2 hw₁.2
      have hunion : W₁ ∪ W₂ = Finset.univ := by
        ext w
        simp [W₁, W₂, em]
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
    by_cases hW₁ : W₁.card = 0
    · have hcol' : IsColorable H (k + 1) := by
        have hlt : ∀ w, (col w).1 < k + 1 := by
          intro w
          have hnot : w ∉ W₁ := by
            rw [Finset.card_eq_zero] at hW₁
            rw [hW₁]
            exact Finset.notMem_empty w
          simp only [W₁, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
          have := (col w).2
          have hne : (col w).1 ≠ k + 1 := fun h => hnot (Fin.ext h)
          omega
        refine ⟨fun w => ⟨(col w).1, hlt w⟩, fun u v hadj heq => ?_⟩
        exact hcol u v hadj (Fin.ext (Fin.mk.inj heq))
      have hcard' : Fintype.card W + (s - 2) * (k + 1 - 1) ≤ Fintype.card V := by
        have : (s - 2) * k ≤ (s - 2) * (k + 1) := Nat.mul_le_mul_left (s - 2) (by omega)
        simp only [Nat.add_sub_cancel] at hcard ⊢
        omega
      exact ih C H hcol' hcard'
    · by_cases hW₂ : W₂.card = 0
      · have hcol' : IsColorable H (k + 1) := by
          have hall : ∀ w, col w = ⟨k + 1, by omega⟩ := by
            intro w
            by_contra hne
            have : w ∈ W₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ w, hne⟩
            rw [Finset.card_eq_zero] at hW₂
            exact Finset.notMem_empty w (hW₂ ▸ this)
          refine ⟨fun _ => ⟨0, by omega⟩, fun u v hadj _ => ?_⟩
          exact hcol u v hadj ((hall u).trans (hall v).symm)
        have hcard' : Fintype.card W + (s - 2) * (k + 1 - 1) ≤ Fintype.card V := by
          have : (s - 2) * k ≤ (s - 2) * (k + 1) := Nat.mul_le_mul_left (s - 2) (by omega)
          simp only [Nat.add_sub_cancel] at hcard ⊢
          omega
        exact ih C H hcol' hcard'
      · have ha : 1 ≤ W₁.card := by omega
        have hb : 1 ≤ W₂.card + (s - 2) * k := by omega
        have hcard_hag : W₁.card + (W₂.card + (s - 2) * k) + s - 2 ≤ Fintype.card V := by
          simp only [Nat.add_sub_cancel] at hcard
          have hmul : (s - 2) * (k + 1) = (s - 2) * k + (s - 2) := by ring
          omega
        rcases haggkvist_path_bipartite C hs ha hb hcard_hag with hP | ⟨A, B, hAB, hAcard, hBcard, hEdges⟩
        · exact Or.inl hP
        · let C_B : SimpleGraph (↥(B : Set V)) := C.induce (B : Set V)
          let H_2 : SimpleGraph (↥(W₂ : Set W)) := H.induce (W₂ : Set W)
          have hcol2 : IsColorable H_2 (k + 1) := by
            have hlt : ∀ w : ↥(W₂ : Set W), (col w.1).1 < k + 1 := by
              intro w
              have hw : w.1 ∈ W₂ := w.2
              simp only [W₂, Finset.mem_filter, Finset.mem_univ, true_and] at hw
              have := (col w.1).2
              have hne : (col w.1).1 ≠ k + 1 := fun h => hw (Fin.ext h)
              omega
            refine ⟨fun w => ⟨(col w.1).1, hlt w⟩, fun u v hadj heq => ?_⟩
            exact hcol u.1 v.1 hadj (Fin.ext (Fin.mk.inj heq))
          have hcard2 :
              Fintype.card (↥(W₂ : Set W)) + (s - 2) * (k + 1 - 1) ≤ Fintype.card (↥(B : Set V)) := by
            simp only [Finset.coe_sort_coe, Fintype.card_coe, Nat.add_sub_cancel]
            omega
          rcases ih C_B H_2 hcol2 hcard2 with hφ | hψ
          · left
            obtain ⟨φ⟩ : Nonempty _ := hφ
            refine ⟨⟨⟨fun i => (φ i).1, fun {i j} hij => φ.toHom.map_rel hij⟩, ?_⟩⟩
            intro i j hij
            exact φ.injective (Subtype.ext hij)
          · right
            obtain ⟨ψ⟩ : Nonempty _ := hψ
            have hcardEq : Fintype.card (↥(W₁ : Set W)) = Fintype.card (↥(A : Set V)) := by
              simp only [Finset.coe_sort_coe, Fintype.card_coe]
              exact hAcard.symm
            let e₁ : ↥(W₁ : Set W) ≃ ↥(A : Set V) := Fintype.equivOfCardEq hcardEq
            have hmem2 : ∀ {w : W}, w ∉ W₁ → w ∈ W₂ := by
              intro w hw
              simp only [W₁, Finset.mem_filter, Finset.mem_univ, true_and] at hw
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩
            let g : W → V := fun w =>
              if hw : w ∈ W₁ then (e₁ ⟨w, hw⟩).1
              else (ψ ⟨w, hmem2 hw⟩).1
            have hg_inj : Function.Injective g := by
              intro u v huv
              by_cases hu : u ∈ W₁ <;> by_cases hv : v ∈ W₁
              · simp only [g, dif_pos hu, dif_pos hv] at huv
                have hsub : (⟨u, hu⟩ : ↥(W₁ : Set W)) = ⟨v, hv⟩ :=
                  e₁.injective (Subtype.ext huv)
                exact congrArg Subtype.val hsub
              · simp only [g, dif_pos hu, dif_neg hv] at huv
                have hA : (e₁ ⟨u, hu⟩).1 ∈ A := (e₁ ⟨u, hu⟩).2
                have hB : (ψ ⟨v, hmem2 hv⟩).1 ∈ B := (ψ ⟨v, hmem2 hv⟩).2
                rw [huv] at hA
                exact False.elim (Finset.disjoint_left.mp hAB hA hB)
              · simp only [g, dif_neg hu, dif_pos hv] at huv
                have hB : (ψ ⟨u, hmem2 hu⟩).1 ∈ B := (ψ ⟨u, hmem2 hu⟩).2
                have hA : (e₁ ⟨v, hv⟩).1 ∈ A := (e₁ ⟨v, hv⟩).2
                rw [huv] at hB
                exact False.elim (Finset.disjoint_left.mp hAB hA hB)
              · simp only [g, dif_neg hu, dif_neg hv] at huv
                have hsub := ψ.injective (Subtype.ext huv)
                exact congrArg Subtype.val hsub
            refine ⟨⟨⟨g, ?_⟩, hg_inj⟩⟩
            intro u v hadj
            by_cases hu : u ∈ W₁ <;> by_cases hv : v ∈ W₁
            · simp only [W₁, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
              exact False.elim (hcol u v hadj (hu.trans hv.symm))
            · simp only [g, dif_pos hu, dif_neg hv]
              exact hEdges _ (e₁ ⟨u, hu⟩).2 _ (ψ ⟨v, hmem2 hv⟩).2
            · simp only [g, dif_neg hu, dif_pos hv]
              exact (Cᶜ.adj_comm _ _).mp (hEdges _ (e₁ ⟨v, hv⟩).2 _ (ψ ⟨u, hmem2 hu⟩).2)
            · simp only [g, dif_neg hu, dif_neg hv]
              have hψadj : C_Bᶜ.Adj (ψ ⟨u, hmem2 hu⟩) (ψ ⟨v, hmem2 hv⟩) :=
                ψ.toHom.map_rel (show H_2.Adj ⟨u, hmem2 hu⟩ ⟨v, hmem2 hv⟩ from hadj)
              exact ⟨fun h => hψadj.1 (Subtype.ext h), hψadj.2⟩

@[category API, AMS 5]
private theorem ramsey_path_general {V W : Type*} [Fintype V] [Fintype W]
    (C : SimpleGraph V) (H : SimpleGraph W)
    {s : ℕ} (hs : 2 ≤ s) (hW : 1 ≤ Fintype.card W)
    (hcard : (s - 1) * (Fintype.card W - 1) + 1 ≤ Fintype.card V) :
    (SimpleGraph.pathGraph s).IsContained C ∨ H.IsContained Cᶜ := by
  have hcol : IsColorable H (Fintype.card W) :=
    ⟨Fintype.equivFin W, fun u v h heq =>
      H.ne_of_adj h ((Fintype.equivFin W).injective heq)⟩
  have hcard' : Fintype.card W + (s - 2) * (Fintype.card W - 1) ≤ Fintype.card V := by
    have h1 : (s - 1) * (Fintype.card W - 1) + 1 =
        Fintype.card W + (s - 2) * (Fintype.card W - 1) := by
      have hs1 : s - 1 = (s - 2) + 1 := by omega
      rw [hs1, add_mul, one_mul]
      omega
    omega
  exact ramsey_path_of_colorable C H hs hW hcol hcard'

@[category API, AMS 5]
private theorem ramsey_path_clique {V : Type*} [Fintype V] [DecidableEq V]
    (C : SimpleGraph V) {s r : ℕ} (hs : 2 ≤ s) (hr : 1 ≤ r)
    (hcard : (s - 1) * (r - 1) + 1 ≤ Fintype.card V) :
    (SimpleGraph.pathGraph s).IsContained C ∨
    ∃ U : Finset V, U.card = r ∧ ∀ u ∈ U, ∀ v ∈ U, u ≠ v → Cᶜ.Adj u v := by
  rcases ramsey_path_general C (⊤ : SimpleGraph (Fin r)) hs
      (by simpa using hr) (by simpa using hcard) with hP | hφ
  · exact Or.inl hP
  · right
    obtain ⟨φ⟩ : Nonempty _ := hφ
    refine ⟨Finset.univ.image φ, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ (show Function.Injective φ from φ.injective),
        Finset.card_univ, Fintype.card_fin]
    · intro u hu v hv huv
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
      have hij : i ≠ j := fun h => huv (congrArg φ h)
      exact φ.toHom.map_rel hij

/- ### Section 5: Cambie–Freschi Proposition 6 -/

@[category API, AMS 5]
private theorem edge_lower_bound_chi {W : Type*} [Fintype W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hδ : ∀ v, 2 ≤ H.degree v) :
    2 * Fintype.card W ≤ 2 * H.edgeSet.ncard ∧
    (3 ≤ chi H → 2 * Fintype.card W + chi H * (chi H - 3) ≤ 2 * H.edgeSet.ncard) := by
  classical
  have hncard : H.edgeSet.ncard = H.edgeFinset.card := by
    rw [Set.ncard_eq_toFinset_card']
    rfl
  have hsum : ∑ v : W, H.degree v = 2 * H.edgeSet.ncard := by
    rw [hncard]
    exact H.sum_degrees_eq_twice_card_edges
  constructor
  · rw [← hsum]
    calc 2 * Fintype.card W
        = ∑ _v : W, 2 := by simp [mul_comm]
      _ ≤ ∑ v : W, H.degree v := Finset.sum_le_sum (fun v _ => hδ v)
  · intro hchi3
    set χ := chi H
    have hPuniv : ¬ IsColorable (H.induce ((Finset.univ : Finset W) : Set W)) (χ - 1) := by
      rintro ⟨f, hf⟩
      refine not_isColorable_of_lt_chi H (by omega : χ - 1 < χ) ?_
      refine ⟨fun w => f ⟨w, Finset.mem_univ w⟩, fun u v hadj => ?_⟩
      exact hf ⟨u, Finset.mem_univ u⟩ ⟨v, Finset.mem_univ v⟩ hadj
    have hex : ∃ n : ℕ, ∃ K : Finset W, K.card = n ∧ ¬ IsColorable (H.induce (K : Set W)) (χ - 1) :=
      ⟨Fintype.card W, Finset.univ, Finset.card_univ, hPuniv⟩
    let m := Nat.find hex
    obtain ⟨K, hKcard, hPK⟩ := Nat.find_spec hex
    have hmin : ∀ K' : Finset W, K'.card < K.card → IsColorable (H.induce (K' : Set W)) (χ - 1) := by
      intro K' hlt
      by_contra hnot
      exact Nat.find_min hex (by omega : K'.card < m) ⟨K', rfl, hnot⟩
    have hχK : χ ≤ K.card := by
      by_contra hlt
      push Not at hlt
      refine hPK ⟨fun x => ⟨(Fintype.equivFin (↥(K : Set W)) x).1, by
        have hlt1 := (Fintype.equivFin (↥(K : Set W)) x).2
        have hcardK : Fintype.card (↥(K : Set W)) = K.card := by
          simp only [Finset.coe_sort_coe, Fintype.card_coe]
        omega⟩, fun u v hadj heq => ?_⟩
      have h1 : Fintype.equivFin (↥(K : Set W)) u = Fintype.equivFin (↥(K : Set W)) v :=
        Fin.ext (Fin.mk.inj heq)
      exact H.ne_of_adj hadj (congrArg Subtype.val ((Fintype.equivFin _).injective h1))
    have hdegK : ∀ v ∈ K, χ - 1 ≤ H.degree v := by
      intro v hvK
      by_contra hlt
      push Not at hlt
      let K' := K.erase v
      have hK'lt : K'.card < K.card := Finset.card_erase_lt_of_mem hvK
      obtain ⟨f, hf⟩ := hmin K' hK'lt
      let N : Finset (↥(K' : Set W)) := K'.attach.filter (fun u => H.Adj v u.1)
      let S : Finset (Fin (χ - 1)) := N.image f
      have hNcard : N.card ≤ H.degree v := by
        have hsub : N.image Subtype.val ⊆ H.neighborFinset v := by
          intro w hw
          obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
          rw [SimpleGraph.mem_neighborFinset]
          exact (Finset.mem_filter.mp hu).2
        have hinj : Function.Injective (Subtype.val : ↥(K' : Set W) → W) := Subtype.val_injective
        calc N.card = (N.image Subtype.val).card := (Finset.card_image_of_injective N hinj).symm
          _ ≤ (H.neighborFinset v).card := Finset.card_le_card hsub
          _ = H.degree v := (H.card_neighborFinset_eq_degree v)
      have hScard : S.card < Fintype.card (Fin (χ - 1)) := by
        rw [Fintype.card_fin]
        exact lt_of_le_of_lt (Finset.card_image_le.trans hNcard) hlt
      have hSne : S ≠ Finset.univ := by
        intro h
        rw [h, Finset.card_univ] at hScard
        exact lt_irrefl _ hScard
      obtain ⟨c₀, _, hc₀⟩ : ∃ c₀ ∈ (Finset.univ : Finset (Fin (χ - 1))), c₀ ∉ S := by
        by_contra hall
        push Not at hall
        exact hSne (Finset.eq_univ_iff_forall.mpr fun c => hall c (Finset.mem_univ c))
      refine hPK ⟨fun x =>
        if hx : x.1 = v then c₀
        else f ⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩, ?_⟩
      intro x y hadj
      by_cases hx : x.1 = v <;> by_cases hy : y.1 = v
      · exact False.elim (H.ne_of_adj hadj (hx.trans hy.symm))
      · simp only [dif_pos hx, dif_neg hy]
        intro heq
        apply hc₀
        rw [heq]
        refine Finset.mem_image.mpr ⟨⟨y.1, Finset.mem_erase.mpr ⟨hy, y.2⟩⟩, ?_, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, by dsimp only; rw [← hx]; exact hadj⟩
      · simp only [dif_neg hx, dif_pos hy]
        intro heq
        apply hc₀
        rw [← heq]
        refine Finset.mem_image.mpr ⟨⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩, ?_, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, by dsimp only; rw [← hy]; exact (H.adj_comm _ _).mp hadj⟩
      · simp only [dif_neg hx, dif_neg hy]
        exact hf ⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩ ⟨y.1, Finset.mem_erase.mpr ⟨hy, y.2⟩⟩ hadj
    have hsplit : ∑ v ∈ K, H.degree v + ∑ v ∈ Kᶜ, H.degree v = ∑ v : W, H.degree v :=
      Finset.sum_add_sum_compl K (fun v => H.degree v)
    have hsumK : K.card * (χ - 1) ≤ ∑ v ∈ K, H.degree v := by
      calc K.card * (χ - 1) = ∑ _v ∈ K, (χ - 1) := by simp
        _ ≤ ∑ v ∈ K, H.degree v := Finset.sum_le_sum (fun v hv => hdegK v hv)
    have hsumKc : Kᶜ.card * 2 ≤ ∑ v ∈ Kᶜ, H.degree v := by
      calc Kᶜ.card * 2 = ∑ _v ∈ Kᶜ, 2 := by simp
        _ ≤ ∑ v ∈ Kᶜ, H.degree v := Finset.sum_le_sum (fun v _ => hδ v)
    have hKc_card : Kᶜ.card = Fintype.card W - K.card := by
      rw [Finset.card_compl]
    have hKleW : K.card ≤ Fintype.card W := Finset.card_le_univ K
    have hmul : χ * (χ - 3) ≤ K.card * (χ - 3) := Nat.mul_le_mul_right (χ - 3) hχK
    have hident : 2 * Fintype.card W + K.card * (χ - 3) = K.card * (χ - 1) + (Fintype.card W - K.card) * 2 := by
      have h1 : χ - 1 = (χ - 3) + 2 := by omega
      rw [h1, mul_add]
      omega
    omega

end


/- === Module2_SmallAndSecondNbhd.lean === -/

section

open SimpleGraph Finset

/-
### Private helpers
-/

@[category API, AMS 5]
private lemma edgeSet_ncard_eq_edgeFinset_card {W : Type*} [Fintype W]
    (H : SimpleGraph W) [DecidableRel H.Adj] :
    H.edgeSet.ncard = H.edgeFinset.card := by
  rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]

@[category API, AMS 5]
private lemma card_le_two_mul_edgeFinset_card {W : Type*} [Fintype W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hnoiso : ∀ v, 0 < H.degree v) :
    Fintype.card W ≤ 2 * H.edgeFinset.card := by
  have h1 : Fintype.card W = ∑ _v : W, 1 := by simp
  have h2 : ∑ _v : W, 1 ≤ ∑ v : W, H.degree v :=
    Finset.sum_le_sum (fun v _ => hnoiso v)
  rw [h1, ← H.sum_degrees_eq_twice_card_edges]
  exact h2

@[category API, AMS 5]
private lemma cycleGraph_isContained_of_cycle' {V : Type*}
    {C : SimpleGraph V} {ℓ : ℕ} (hℓ : 3 ≤ ℓ)
    (f : Fin ℓ → V) (hf : Function.Injective f)
    (hadj : ∀ i : Fin ℓ, C.Adj (f i) (f ⟨(i.1 + 1) % ℓ, Nat.mod_lt _ (by omega)⟩)) :
    (SimpleGraph.cycleGraph ℓ).IsContained C := by
  obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 3 := ⟨ℓ - 3, by omega⟩
  refine ⟨⟨⟨f, ?_⟩, hf⟩⟩
  intro u v huv
  rw [SimpleGraph.cycleGraph_adj] at huv
  have hsucc : ∀ a b : Fin (m + 3), b - a = 1 →
      b = ⟨(a.1 + 1) % (m + 3), Nat.mod_lt _ (by omega)⟩ := by
    intro a b hba
    have hb : b = a + 1 := eq_add_of_sub_eq' hba
    subst hb
    ext
    simp [Fin.val_add]
  rcases huv with huv | hvu
  · have hu := hsucc v u huv
    rw [hu]
    exact (C.adj_comm _ _).mp (hadj v)
  · have hv := hsucc u v hvu
    rw [hv]
    exact hadj u

@[category API, AMS 5]
private lemma cycleGraph_three_isContained_of_triangle {V : Type*}
    {C : SimpleGraph V} {a b c : V}
    (hab : C.Adj a b) (hbc : C.Adj b c) (hca : C.Adj c a) :
    (SimpleGraph.cycleGraph 3).IsContained C := by
  let f : Fin 3 → V := ![a, b, c]
  have hab_ne : a ≠ b := C.ne_of_adj hab
  have hbc_ne : b ≠ c := C.ne_of_adj hbc
  have hca_ne : c ≠ a := C.ne_of_adj hca
  have hinj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢
    · exact absurd hij hab_ne
    · exact absurd hij hca_ne.symm
    · exact absurd hij hab_ne.symm
    · exact absurd hij hbc_ne
    · exact absurd hij hca_ne
    · exact absurd hij hbc_ne.symm
  refine cycleGraph_isContained_of_cycle' (by omega) f hinj ?_
  intro i
  fin_cases i
  · simpa [f] using hab
  · simpa [f] using hbc
  · simpa [f] using hca

@[category API, AMS 5]
private lemma induce_edgeFinset_card_eq {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (S : Finset W) :
    (H.induce (S : Set W)).edgeFinset.card =
      (H.edgeFinset.filter (fun e => ∀ v ∈ e, v ∈ S)).card := by
  classical
  refine Finset.card_nbij (Sym2.map Subtype.val) ?_ ?_ ?_
  · intro e he
    rw [Finset.mem_coe, SimpleGraph.mem_edgeFinset] at he
    rw [Finset.mem_coe, Finset.mem_filter, SimpleGraph.mem_edgeFinset]
    induction e using Sym2.ind with
    | _ x y =>
      refine ⟨he, ?_⟩
      intro v hv
      simp only [Sym2.map_mk, Sym2.mem_iff] at hv
      rcases hv with rfl | rfl
      · exact x.2
      · exact y.2
  · intro e₁ _ e₂ _ h
    exact Sym2.map.injective Subtype.val_injective h
  · intro e he
    rw [Finset.mem_coe, Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he
    rcases he with ⟨hedge, hmem⟩
    induction e using Sym2.ind with
    | _ x y =>
      have hx : x ∈ S := hmem x (by simp)
      have hy : y ∈ S := hmem y (by simp)
      refine ⟨s(⟨x, hx⟩, ⟨y, hy⟩), ?_, ?_⟩
      · rw [Finset.mem_coe, SimpleGraph.mem_edgeFinset]
        exact hedge
      · simp

@[category API, AMS 5]
private lemma induce_edgeSet_ncard_eq {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (S : Finset W) :
    (H.induce (S : Set W)).edgeSet.ncard =
      (H.edgeFinset.filter (fun e => ∀ v ∈ e, v ∈ S)).card := by
  rw [edgeSet_ncard_eq_edgeFinset_card, induce_edgeFinset_card_eq]

@[category API, AMS 5]
private lemma exists_adj_mem_notMem_of_walk {W : Type*} {H : SimpleGraph W}
    {T : Finset W} {a b : W} (p : H.Walk a b) (ha : a ∈ T) (hb : b ∉ T) :
    ∃ x ∈ T, ∃ y ∉ T, H.Adj x y := by
  induction p with
  | nil => exact absurd ha hb
  | @cons u v w huv q ih =>
    by_cases hv : v ∈ T
    · exact ih hv hb
    · exact ⟨u, ha, v, hv, huv⟩

/-
### 1. Connected finite graph edge lower bound
-/

@[category API, AMS 5]
private theorem card_le_edgeSet_ncard_add_one_of_connected {W : Type*} [Fintype W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hconn : H.Connected) :
    Fintype.card W ≤ H.edgeSet.ncard + 1 := by
  classical
  rw [edgeSet_ncard_eq_edgeFinset_card]
  have hstep : ∀ k : ℕ, ∀ (T : Finset W) (E : Finset (Sym2 W)),
      T.Nonempty →
      E ⊆ H.edgeFinset →
      (∀ e ∈ E, ∀ v ∈ e, v ∈ T) →
      T.card ≤ E.card + 1 →
      Fintype.card W - T.card ≤ k →
      Fintype.card W ≤ H.edgeFinset.card + 1 := by
    intro k
    induction k with
    | zero =>
      intro T E _ hE _ hTE hk
      have hcard : Fintype.card W ≤ T.card := by omega
      have hEc : E.card ≤ H.edgeFinset.card := Finset.card_le_card hE
      omega
    | succ k ih =>
      intro T E hTne hE hET hTE hk
      by_cases hdone : Fintype.card W ≤ T.card
      · have hEc : E.card ≤ H.edgeFinset.card := Finset.card_le_card hE
        omega
      · have hlt : T.card < (Finset.univ : Finset W).card := by
          simpa [Finset.card_univ] using Nat.lt_of_not_ge hdone
        obtain ⟨w, -, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        obtain ⟨u, hu⟩ := hTne
        obtain ⟨p⟩ := hconn.preconnected u w
        obtain ⟨x, hx, y, hy, hxy⟩ := exists_adj_mem_notMem_of_walk p hu hw
        let T' := insert y T
        let E' := insert s(x, y) E
        have hs_not_mem : s(x, y) ∉ E := by
          intro hmem
          exact hy (hET s(x, y) hmem y (by simp))
        have hT'_card : T'.card = T.card + 1 := Finset.card_insert_of_notMem hy
        have hE'_card : E'.card = E.card + 1 := Finset.card_insert_of_notMem hs_not_mem
        refine ih T' E' ⟨y, Finset.mem_insert_self y T⟩ ?_ ?_ ?_ ?_
        · intro e he
          rw [Finset.mem_insert] at he
          rcases he with rfl | he
          · rw [SimpleGraph.mem_edgeFinset]
            exact hxy
          · exact hE he
        · intro e he v hv
          rw [Finset.mem_insert] at he
          rcases he with rfl | he
          · simp only [Sym2.mem_iff] at hv
            rcases hv with rfl | rfl
            · exact Finset.mem_insert_of_mem hx
            · exact Finset.mem_insert_self v T
          · exact Finset.mem_insert_of_mem (hET e he v hv)
        · omega
        · omega
  obtain ⟨v₀⟩ := hconn.nonempty
  exact hstep (Fintype.card W) {v₀} ∅ ⟨v₀, Finset.mem_singleton_self v₀⟩
    (Finset.empty_subset _) (by simp) (by simp) (by omega)

/-
### 2. Case k = 1 (ℓ = 3): R(C_3, H) ≤ 3m
-/

@[category API, AMS 5]
private lemma ramsey_C3_le_three_mul_aux :
    ∀ (m : ℕ), 1 ≤ m →
    ∀ {V W : Type*} [Fintype V] [Fintype W]
      (C : SimpleGraph V) (H : SimpleGraph W) [DecidableRel H.Adj],
      (∀ v, 0 < H.degree v) →
      H.edgeSet.ncard = m →
      3 * m ≤ Fintype.card V →
      (SimpleGraph.cycleGraph 3).IsContained C ∨ H.IsContained Cᶜ := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm V W _ _ C H _ hnoiso hm_eq hcard
    classical
    have hEdgeCard : H.edgeFinset.card = m := by
      rw [← edgeSet_ncard_eq_edgeFinset_card, hm_eq]
    by_cases hm1 : m = 1
    · -- Base case: m = 1
      subst hm1
      have hcardV : 3 ≤ Fintype.card V := by omega
      have hHcard1 : H.edgeFinset.card = 1 := hEdgeCard
      obtain ⟨e, he_eq⟩ := Finset.card_eq_one.mp hHcard1
      have he_mem : e ∈ H.edgeFinset := by rw [he_eq]; exact Finset.mem_singleton_self e
      induction e using Sym2.ind with
      | _ a b =>
        have hab : H.Adj a b := (SimpleGraph.mem_edgeFinset).mp he_mem
        have hab_ne : a ≠ b := H.ne_of_adj hab
        have hW_mem : ∀ w : W, w = a ∨ w = b := by
          intro w
          have hdeg : 0 < H.degree w := hnoiso w
          rw [SimpleGraph.degree, Finset.card_pos] at hdeg
          obtain ⟨w', hw'⟩ := hdeg
          have hadj : H.Adj w w' := (SimpleGraph.mem_neighborFinset H w w').mp hw'
          have hmem : s(w, w') ∈ H.edgeFinset := (SimpleGraph.mem_edgeFinset).mpr hadj
          rw [he_eq, Finset.mem_singleton] at hmem
          have hwin : w ∈ s(a, b) := by
            rw [← hmem]
            exact Sym2.mem_mk_left w w'
          simpa [Sym2.mem_iff] using hwin
        by_cases hnonedge : ∃ x y : V, x ≠ y ∧ ¬ C.Adj x y
        · obtain ⟨x, y, hxy_ne, hxy_notadj⟩ := hnonedge
          right
          let f : W → V := fun w => if w = a then x else y
          refine ⟨⟨⟨f, ?_⟩, ?_⟩⟩
          · intro w₁ w₂ h12
            have hne : w₁ ≠ w₂ := H.ne_of_adj h12
            rcases hW_mem w₁ with rfl | rfl <;> rcases hW_mem w₂ with rfl | rfl
            · exact absurd rfl hne
            · simp only [f, ite_true, if_neg hab_ne.symm, SimpleGraph.compl_adj]
              exact ⟨hxy_ne, hxy_notadj⟩
            · simp only [f, ite_true, if_neg hab_ne.symm, SimpleGraph.compl_adj]
              exact ⟨hxy_ne.symm, fun h => hxy_notadj ((C.adj_comm _ _).mp h)⟩
            · exact absurd rfl hne
          · intro w₁ w₂ hf
            change f w₁ = f w₂ at hf
            rcases hW_mem w₁ with rfl | rfl <;> rcases hW_mem w₂ with rfl | rfl
            · rfl
            · dsimp only [f] at hf
              rw [if_pos rfl, if_neg hab_ne.symm] at hf
              exact absurd hf hxy_ne
            · dsimp only [f] at hf
              rw [if_neg hab_ne.symm, if_pos rfl] at hf
              exact absurd hf.symm hxy_ne
            · rfl
        · push Not at hnonedge
          left
          have h3 : 3 ≤ (Finset.univ : Finset V).card := by simpa [Finset.card_univ] using hcardV
          obtain ⟨S, -, hScard⟩ := Finset.exists_subset_card_eq h3
          let g := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hScard] : Fintype.card S = 3)
          let eV : Fin 3 ↪ V := g.symm.toEmbedding.trans (Function.Embedding.subtype _)
          have h01 : eV 0 ≠ eV 1 := eV.injective.ne (by decide)
          have h12 : eV 1 ≠ eV 2 := eV.injective.ne (by decide)
          have h20 : eV 2 ≠ eV 0 := eV.injective.ne (by decide)
          exact cycleGraph_three_isContained_of_triangle
            (hnonedge _ _ h01) (hnonedge _ _ h12) (hnonedge _ _ h20)
    · -- Step case: 2 ≤ m
      have hm2 : 2 ≤ m := by omega
      have hEdgeNonempty : H.edgeFinset.Nonempty :=
        Finset.card_pos.mp (by omega)
      obtain ⟨e₀, he₀⟩ := hEdgeNonempty
      have hWnonempty : Nonempty W := by
        induction e₀ using Sym2.ind with
        | _ x _ => exact ⟨x⟩
      obtain ⟨v₀⟩ := hWnonempty
      let S₁ : Finset W := Finset.univ.filter (fun w => H.Reachable v₀ w)
      let S₂ : Finset W := Finset.univ \ S₁
      have hv₀S₁ : v₀ ∈ S₁ := by simp [S₁]
      have hno_cross : ∀ x y : W, H.Adj x y → (x ∈ S₁ ↔ y ∈ S₁) := by
        intro x y hxy
        simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun hx => hx.trans hxy.reachable,
          fun hy => hy.trans ((H.adj_comm _ _).mp hxy).reachable⟩
      by_cases hS₂ : S₂.Nonempty
      · -- Subcase A: H is disconnected (S₂ is nonempty)
        let H₁ := H.induce (S₁ : Set W)
        let H₂ := H.induce (S₂ : Set W)
        have hS₁_noiso : ∀ x : S₁, 0 < H₁.degree x := by
          intro x
          have hx := hnoiso x.1
          rw [SimpleGraph.degree, Finset.card_pos] at hx ⊢
          obtain ⟨y, hy⟩ := hx
          have hadj : H.Adj x.1 y := (SimpleGraph.mem_neighborFinset H x.1 y).mp hy
          have hyS₁ : y ∈ S₁ := (hno_cross x.1 y hadj).mp x.2
          exact ⟨⟨y, hyS₁⟩, (SimpleGraph.mem_neighborFinset H₁ x ⟨y, hyS₁⟩).mpr hadj⟩
        have hS₂_noiso : ∀ x : S₂, 0 < H₂.degree x := by
          intro x
          have hx := hnoiso x.1
          rw [SimpleGraph.degree, Finset.card_pos] at hx ⊢
          obtain ⟨y, hy⟩ := hx
          have hadj : H.Adj x.1 y := (SimpleGraph.mem_neighborFinset H x.1 y).mp hy
          have hx_not_S₁ : x.1 ∉ S₁ := (Finset.mem_sdiff.mp x.2).2
          have hy_not_S₁ : y ∉ S₁ := fun h => hx_not_S₁ ((hno_cross x.1 y hadj).mpr h)
          have hyS₂ : y ∈ S₂ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy_not_S₁⟩
          exact ⟨⟨y, hyS₂⟩, (SimpleGraph.mem_neighborFinset H₂ x ⟨y, hyS₂⟩).mpr hadj⟩
        have hm₁_pos : 1 ≤ H₁.edgeSet.ncard := by
          rw [edgeSet_ncard_eq_edgeFinset_card]
          have h := hS₁_noiso ⟨v₀, hv₀S₁⟩
          rw [SimpleGraph.degree, Finset.card_pos] at h
          obtain ⟨y, hy⟩ := h
          exact Finset.card_pos.mpr ⟨s(⟨v₀, hv₀S₁⟩, y),
            (SimpleGraph.mem_edgeFinset).mpr ((SimpleGraph.mem_neighborFinset H₁ _ y).mp hy)⟩
        have hm₂_pos : 1 ≤ H₂.edgeSet.ncard := by
          rw [edgeSet_ncard_eq_edgeFinset_card]
          obtain ⟨w₂, hw₂⟩ := hS₂
          have h := hS₂_noiso ⟨w₂, hw₂⟩
          rw [SimpleGraph.degree, Finset.card_pos] at h
          obtain ⟨y, hy⟩ := h
          exact Finset.card_pos.mpr ⟨s(⟨w₂, hw₂⟩, y),
            (SimpleGraph.mem_edgeFinset).mpr ((SimpleGraph.mem_neighborFinset H₂ _ y).mp hy)⟩
        have hm_sum : H₁.edgeSet.ncard + H₂.edgeSet.ncard = m := by
          rw [induce_edgeSet_ncard_eq, induce_edgeSet_ncard_eq, ← hEdgeCard]
          rw [← Finset.card_union_of_disjoint]
          · congr 1
            ext e
            simp only [Finset.mem_union, Finset.mem_filter]
            constructor
            · rintro (⟨he, _⟩ | ⟨he, _⟩) <;> exact he
            · intro he
              have hadj := (SimpleGraph.mem_edgeFinset).mp he
              induction e using Sym2.ind with
              | _ x y =>
                by_cases hx : x ∈ S₁
                · left
                  refine ⟨he, ?_⟩
                  intro v hv
                  rcases Sym2.mem_iff.mp hv with hv | hv
                  · rw [hv]; exact hx
                  · rw [hv]; exact (hno_cross x y hadj).mp hx
                · right
                  refine ⟨he, ?_⟩
                  intro v hv
                  rcases Sym2.mem_iff.mp hv with hv | hv
                  · rw [hv]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩
                  · rw [hv]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ y,
                      fun hy => hx ((hno_cross x y hadj).mpr hy)⟩
          · rw [Finset.disjoint_left]
            intro e he₁ he₂
            rw [Finset.mem_filter] at he₁ he₂
            induction e using Sym2.ind with
            | _ x y =>
              have hx₁ : x ∈ S₁ := he₁.2 x (by simp)
              have hx₂ : x ∈ S₂ := he₂.2 x (by simp)
              exact (Finset.mem_sdiff.mp hx₂).2 hx₁
        have hm₁_lt : H₁.edgeSet.ncard < m := by omega
        have hm₂_lt : H₂.edgeSet.ncard < m := by omega
        have h1 := ih H₁.edgeSet.ncard hm₁_lt hm₁_pos C H₁ hS₁_noiso rfl (by omega)
        rcases h1 with hC3 | hH₁_in
        · exact Or.inl hC3
        · obtain ⟨f₁⟩ := hH₁_in
          let Im₁ : Finset V := Finset.univ.image f₁
          let V₂ : Finset V := Finset.univ \ Im₁
          have hIm₁_card : Im₁.card = Fintype.card S₁ := by
            have hinj : Function.Injective (⇑f₁) := f₁.injective
            dsimp only [Im₁]
            rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
            simp only [Finset.coe_sort_coe]
          have hS₁_card : Fintype.card S₁ ≤ 2 * H₁.edgeSet.ncard := by
            rw [edgeSet_ncard_eq_edgeFinset_card]
            exact card_le_two_mul_edgeFinset_card H₁ hS₁_noiso
          have hV₂_card : 3 * H₂.edgeSet.ncard ≤ Fintype.card V₂ := by
            rw [Fintype.card_coe]
            have hsub : Im₁ ⊆ Finset.univ := Finset.subset_univ _
            have hdiff : V₂.card = Fintype.card V - Im₁.card := by
              rw [Finset.card_sdiff_of_subset hsub, Finset.card_univ]
            omega
          have h2 := ih H₂.edgeSet.ncard hm₂_lt hm₂_pos (C.induce (V₂ : Set V)) H₂
            hS₂_noiso rfl hV₂_card
          rcases h2 with hC3_2 | hH₂_in
          · obtain ⟨gC3⟩ := hC3_2
            left
            refine ⟨⟨⟨fun i => (gC3 i).1, ?_⟩, ?_⟩⟩
            · intro i j hij
              exact gC3.toHom.map_rel hij
            · intro i j hij
              exact gC3.injective (Subtype.ext hij)
          · obtain ⟨f₂⟩ := hH₂_in
            right
            let f : W → V := fun w =>
              if hw : w ∈ S₁ then f₁ ⟨w, hw⟩
              else (f₂ ⟨w, Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hw⟩⟩).1
            refine ⟨⟨⟨f, ?_⟩, ?_⟩⟩
            · intro w₁ w₂ h12
              by_cases hw₁ : w₁ ∈ S₁
              · have hw₂ : w₂ ∈ S₁ := (hno_cross w₁ w₂ h12).mp hw₁
                dsimp only [f]
                rw [dif_pos hw₁, dif_pos hw₂]
                exact f₁.toHom.map_rel h12
              · have hw₂ : w₂ ∉ S₁ := fun h => hw₁ ((hno_cross w₁ w₂ h12).mpr h)
                dsimp only [f]
                rw [dif_neg hw₁, dif_neg hw₂]
                have hrel := f₂.toHom.map_rel
                  (a := ⟨w₁, Finset.mem_sdiff.mpr ⟨Finset.mem_univ w₁, hw₁⟩⟩)
                  (b := ⟨w₂, Finset.mem_sdiff.mpr ⟨Finset.mem_univ w₂, hw₂⟩⟩) h12
                rw [SimpleGraph.compl_adj] at hrel ⊢
                exact ⟨fun h => hrel.1 (Subtype.ext h), hrel.2⟩
            · intro w₁ w₂ hfeq
              change f w₁ = f w₂ at hfeq
              by_cases hw₁ : w₁ ∈ S₁ <;> by_cases hw₂ : w₂ ∈ S₁
              · dsimp only [f] at hfeq
                rw [dif_pos hw₁, dif_pos hw₂] at hfeq
                exact congrArg Subtype.val (f₁.injective hfeq)
              · dsimp only [f] at hfeq
                rw [dif_pos hw₁, dif_neg hw₂] at hfeq
                have hin : f₁ ⟨w₁, hw₁⟩ ∈ Im₁ :=
                  Finset.mem_image.mpr ⟨⟨w₁, hw₁⟩, Finset.mem_univ _, rfl⟩
                have hout : (f₂ ⟨w₂, Finset.mem_sdiff.mpr ⟨Finset.mem_univ w₂, hw₂⟩⟩).1 ∉ Im₁ :=
                  (Finset.mem_sdiff.mp (f₂ ⟨w₂, _⟩).2).2
                rw [hfeq] at hin
                exact absurd hin hout
              · dsimp only [f] at hfeq
                rw [dif_neg hw₁, dif_pos hw₂] at hfeq
                have hin : f₁ ⟨w₂, hw₂⟩ ∈ Im₁ :=
                  Finset.mem_image.mpr ⟨⟨w₂, hw₂⟩, Finset.mem_univ _, rfl⟩
                have hout : (f₂ ⟨w₁, Finset.mem_sdiff.mpr ⟨Finset.mem_univ w₁, hw₁⟩⟩).1 ∉ Im₁ :=
                  (Finset.mem_sdiff.mp (f₂ ⟨w₁, _⟩).2).2
                rw [← hfeq] at hin
                exact absurd hin hout
              · dsimp only [f] at hfeq
                rw [dif_neg hw₁, dif_neg hw₂] at hfeq
                exact congrArg Subtype.val (f₂.injective (Subtype.ext hfeq))
      · -- Subcase B: H is connected
        rw [Finset.not_nonempty_iff_eq_empty] at hS₂
        have hallS₁ : ∀ w : W, w ∈ S₁ := by
          intro w
          by_contra hw
          have : w ∈ S₂ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hw⟩
          rw [hS₂] at this
          exact Finset.notMem_empty w this
        have hconn : H.Connected := by
          have : Nonempty W := ⟨v₀⟩
          refine ⟨?_⟩
          intro x y
          have hx : H.Reachable v₀ x := (Finset.mem_filter.mp (hallS₁ x)).2
          have hy : H.Reachable v₀ y := (Finset.mem_filter.mp (hallS₁ y)).2
          exact hx.symm.trans hy
        set n := Fintype.card W with hn_def
        have hn_le : n ≤ m + 1 := by
          rw [hn_def, ← hm_eq]
          exact card_le_edgeSet_ncard_add_one_of_connected H hconn
        have hn3 : 3 ≤ n := by
          by_contra hlt
          push Not at hlt
          have hsum_le : ∑ v : W, H.degree v ≤ ∑ _v : W, (n - 1) := by
            refine Finset.sum_le_sum (fun v _ => ?_)
            have hd := H.degree_lt_card_verts v
            omega
          rw [H.sum_degrees_eq_twice_card_edges, hEdgeCard,
              Finset.sum_const, Finset.card_univ, smul_eq_mul, ← hn_def] at hsum_le
          have hprod : n * (n - 1) ≤ 2 := by
            interval_cases n <;> omega
          omega
        -- If C has a triangle, we are done immediately.
        by_cases hC3 : (SimpleGraph.cycleGraph 3).IsContained C
        · exact Or.inl hC3
        -- Otherwise C is triangle-free.
        -- If some v ∈ V has C-degree ≥ n, its C-neighborhood is an independent set of size ≥ n.
        by_cases hbigdeg : ∃ v : V, n ≤ C.degree v
        · obtain ⟨v, hv⟩ := hbigdeg
          right
          have hle_nb : n ≤ (C.neighborFinset v).card := by rwa [SimpleGraph.degree] at hv
          obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hle_nb
          let eW := Fintype.equivFin W
          let eT := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hTcard] : Fintype.card T = n)
          let f : W → V := fun w => (eT.symm (eW w)).1
          refine ⟨⟨⟨f, ?_⟩, ?_⟩⟩
          · intro w₁ w₂ h12
            have hne : w₁ ≠ w₂ := H.ne_of_adj h12
            have hfne : f w₁ ≠ f w₂ := by
              intro heq
              exact hne (eW.injective (eT.symm.injective (Subtype.ext heq)))
            rw [SimpleGraph.compl_adj]
            refine ⟨hfne, ?_⟩
            intro hadj
            have h1 : C.Adj v (f w₁) :=
              (SimpleGraph.mem_neighborFinset C v (f w₁)).mp (hTsub (eT.symm (eW w₁)).2)
            have h2 : C.Adj v (f w₂) :=
              (SimpleGraph.mem_neighborFinset C v (f w₂)).mp (hTsub (eT.symm (eW w₂)).2)
            exact hC3 (cycleGraph_three_isContained_of_triangle h1 hadj ((C.adj_comm _ _).mp h2))
          · intro w₁ w₂ heq
            exact eW.injective (eT.symm.injective (Subtype.ext heq))
        · -- Every v ∈ V has C.degree v ≤ n - 1.
          push Not at hbigdeg
          have hCdeg : ∀ v : V, (C.neighborFinset v).card ≤ n - 1 := by
            intro v
            have := hbigdeg v
            rw [SimpleGraph.degree] at this
            omega
          obtain ⟨u, -, hu_min⟩ :=
            Finset.exists_min_image Finset.univ (fun v : W => H.degree v)
              ⟨v₀, Finset.mem_univ v₀⟩
          set δ := H.degree u with hδ_def
          have hδ_pos : 1 ≤ δ := hnoiso u
          have hδ_mul : δ * n ≤ 2 * m := by
            have h1 : ∑ _v : W, δ ≤ ∑ v : W, H.degree v :=
              Finset.sum_le_sum (fun v _ => hu_min v (Finset.mem_univ v))
            rw [H.sum_degrees_eq_twice_card_edges, hEdgeCard,
                Finset.sum_const, Finset.card_univ, smul_eq_mul, ← hn_def] at h1
            rw [mul_comm]
            exact h1
          let S' : Finset W := Finset.univ.erase u
          let H' := H.induce (S' : Set W)
          have hS'_card : Fintype.card S' = n - 1 := by
            rw [Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]
          have hH'_noiso : ∀ w : S', 0 < H'.degree w := by
            intro w
            by_contra h0
            push Not at h0
            have hw0 : H'.degree w = 0 := Nat.eq_zero_of_le_zero h0
            have hw_nbhd_sub : H.neighborFinset w.1 ⊆ {u} := by
              intro z hz
              rw [Finset.mem_singleton]
              by_contra hzu
              have hzS' : z ∈ S' := Finset.mem_erase.mpr ⟨hzu, Finset.mem_univ z⟩
              have hadj : H'.Adj w ⟨z, hzS'⟩ := (SimpleGraph.mem_neighborFinset H w.1 z).mp hz
              have hmem : (⟨z, hzS'⟩ : S') ∈ H'.neighborFinset w :=
                (SimpleGraph.mem_neighborFinset H' w ⟨z, hzS'⟩).mpr hadj
              have hpos : 0 < H'.degree w := Finset.card_pos.mpr ⟨_, hmem⟩
              omega
            have hdeg_w_le : H.degree w.1 ≤ 1 := by
              calc H.degree w.1 = (H.neighborFinset w.1).card := rfl
                _ ≤ ({u} : Finset W).card := Finset.card_le_card hw_nbhd_sub
                _ = 1 := Finset.card_singleton u
            have hdeg_w : H.degree w.1 = 1 := by have := hnoiso w.1; omega
            have hwu : H.Adj w.1 u := by
              have hne : (H.neighborFinset w.1).Nonempty := by
                rw [Finset.nonempty_iff_ne_empty]
                intro hemp
                have : H.degree w.1 = 0 := by rw [SimpleGraph.degree, hemp, Finset.card_empty]
                omega
              obtain ⟨z, hz⟩ := hne
              have hzu : z = u := Finset.mem_singleton.mp (hw_nbhd_sub hz)
              rw [← hzu]
              exact (SimpleGraph.mem_neighborFinset H w.1 z).mp hz
            have hdeg_u : H.degree u = 1 := by
              have hle := hu_min w.1 (Finset.mem_univ _)
              omega
            have hu_nbhd : H.neighborFinset u = {w.1} := by
              apply Finset.eq_singleton_iff_unique_mem.mpr
              refine ⟨(SimpleGraph.mem_neighborFinset H u w.1).mpr ((H.adj_comm _ _).mp hwu), ?_⟩
              intro z hz
              by_contra hzw
              have hsub : ({w.1, z} : Finset W) ⊆ H.neighborFinset u := by
                intro t ht
                simp only [Finset.mem_insert, Finset.mem_singleton] at ht
                rcases ht with rfl | rfl
                · exact (SimpleGraph.mem_neighborFinset H u w.1).mpr ((H.adj_comm _ _).mp hwu)
                · exact hz
              have h2 : 2 ≤ H.degree u := by
                calc 2 = ({w.1, z} : Finset W).card := (Finset.card_pair (Ne.symm hzw)).symm
                  _ ≤ (H.neighborFinset u).card := Finset.card_le_card hsub
              omega
            have hwalk_mem : ∀ {x y : W}, H.Walk x y → (x = u ∨ x = w.1) → (y = u ∨ y = w.1) := by
              intro x y p hx
              induction p with
              | nil => exact hx
              | @cons a b c hab q ih =>
                apply ih
                rcases hx with ha | ha
                · right
                  rw [ha] at hab
                  have hb : b ∈ H.neighborFinset u :=
                    (SimpleGraph.mem_neighborFinset H u b).mpr hab
                  rw [hu_nbhd, Finset.mem_singleton] at hb
                  exact hb
                · left
                  rw [ha] at hab
                  have hb : b ∈ H.neighborFinset w.1 :=
                    (SimpleGraph.mem_neighborFinset H w.1 b).mpr hab
                  exact Finset.mem_singleton.mp (hw_nbhd_sub hb)
            have huniv_sub : (Finset.univ : Finset W) ⊆ {u, w.1} := by
              intro x _
              obtain ⟨p⟩ := hconn.preconnected u x
              have hx := hwalk_mem p (Or.inl rfl)
              simp [hx]
            have hn2 : n ≤ 2 := by
              calc n = (Finset.univ : Finset W).card := (Finset.card_univ).symm
                _ ≤ ({u, w.1} : Finset W).card := Finset.card_le_card huniv_sub
                _ ≤ 2 := Finset.card_le_two
            omega
          have hH'_edges : H'.edgeSet.ncard + δ = m := by
            rw [induce_edgeSet_ncard_eq, ← hEdgeCard]
            have hfilt_eq :
                H.edgeFinset.filter (fun e => ∀ v ∈ e, v ∈ S') =
                  H.edgeFinset.filter (fun e => u ∉ e) := by
              ext e
              simp only [Finset.mem_filter, S', Finset.mem_erase, Finset.mem_univ, and_true]
              constructor
              · rintro ⟨he, h⟩
                exact ⟨he, fun hu => h u hu rfl⟩
              · rintro ⟨he, hu⟩
                exact ⟨he, fun v hv hvu => hu (hvu ▸ hv)⟩
            have hEu : (H.edgeFinset.filter (fun e => u ∈ e)).card = δ := by
              rw [hδ_def, SimpleGraph.degree]
              symm
              refine Finset.card_nbij (fun w => s(u, w)) ?_ ?_ ?_
              · intro w hw
                rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hw
                rw [Finset.mem_coe, Finset.mem_filter, SimpleGraph.mem_edgeFinset]
                exact ⟨hw, Sym2.mem_mk_left u w⟩
              · intro w₁ _ w₂ _ h
                have hpair := Sym2.eq_iff.mp h
                rcases hpair with ⟨_, h2⟩ | ⟨h1, h2⟩
                · exact h2
                · exact h2.trans h1
              · intro e he
                rw [Finset.mem_coe, Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he
                rcases he with ⟨hedge, hu_mem⟩
                induction e using Sym2.ind with
                | _ x y =>
                  rcases Sym2.mem_iff.mp hu_mem with rfl | rfl
                  · refine ⟨y, ?_, rfl⟩
                    rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset]
                    exact hedge
                  · refine ⟨x, ?_, Sym2.eq_swap⟩
                    rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset]
                    exact (H.adj_comm _ _).mp hedge
            rw [hfilt_eq, ← hEu, add_comm]
            exact Finset.card_filter_add_card_filter_not (fun e => u ∈ e)
          have hH'_pos : 1 ≤ H'.edgeSet.ncard := by
            rw [edgeSet_ncard_eq_edgeFinset_card]
            have hS'_ne : S'.Nonempty := by
              rw [← Finset.card_pos]
              have : S'.card = n - 1 := by
                rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]
              omega
            obtain ⟨w, hw⟩ := hS'_ne
            have h := hH'_noiso ⟨w, hw⟩
            rw [SimpleGraph.degree, Finset.card_pos] at h
            obtain ⟨z, hz⟩ := h
            exact Finset.card_pos.mpr ⟨s(⟨w, hw⟩, z),
              (SimpleGraph.mem_edgeFinset).mpr ((SimpleGraph.mem_neighborFinset H' _ z).mp hz)⟩
          have hH'_lt : H'.edgeSet.ncard < m := by omega
          have hIH := ih H'.edgeSet.ncard hH'_lt hH'_pos C H' hH'_noiso rfl (by omega)
          rcases hIH with hC3' | hH'_in
          · exact Or.inl hC3'
          · obtain ⟨f'⟩ := hH'_in
            right
            let Im' : Finset V := Finset.univ.image (fun x : S' => f' x)
            let N_u : Finset S' := Finset.univ.filter (fun x : S' => H.Adj u x.1)
            let Forb : Finset V := Im' ∪ N_u.biUnion (fun x => C.neighborFinset (f' x))
            have hNu_card : N_u.card ≤ δ := by
              have hcard_eq : N_u.card ≤ (H.neighborFinset u).card := by
                refine Finset.card_le_card_of_injOn Subtype.val ?_ ?_
                · intro x hx
                  rw [Finset.mem_coe, Finset.mem_filter] at hx
                  rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset]
                  exact hx.2
                · intro a _ b _ hab
                  exact Subtype.ext hab
              exact hcard_eq
            have hForb_le : Forb.card ≤ (δ + 1) * (n - 1) := by
              have h1 : Forb.card ≤ Im'.card + (N_u.biUnion (fun x => C.neighborFinset (f' x))).card :=
                Finset.card_union_le _ _
              have h2 : Im'.card ≤ n - 1 := by
                calc Im'.card ≤ (Finset.univ : Finset S').card := Finset.card_image_le
                  _ = Fintype.card S' := Finset.card_univ
                  _ = n - 1 := hS'_card
              have h3 : (N_u.biUnion (fun x => C.neighborFinset (f' x))).card ≤ δ * (n - 1) := by
                calc (N_u.biUnion (fun x => C.neighborFinset (f' x))).card
                    ≤ ∑ x ∈ N_u, (C.neighborFinset (f' x)).card := Finset.card_biUnion_le
                  _ ≤ ∑ _x ∈ N_u, (n - 1) := Finset.sum_le_sum (fun x _ => hCdeg (f' x))
                  _ = N_u.card * (n - 1) := by rw [Finset.sum_const, smul_eq_mul]
                  _ ≤ δ * (n - 1) := Nat.mul_le_mul_right (n - 1) hNu_card
              calc Forb.card ≤ (n - 1) + δ * (n - 1) := by omega
                _ = (δ + 1) * (n - 1) := by ring
            have hForb_lt : Forb.card < (Finset.univ : Finset V).card := by
              rw [Finset.card_univ]
              have hlt3m : (δ + 1) * (n - 1) < 3 * m := by
                by_cases hδ1 : δ = 1
                · rw [hδ1]; omega
                · have hδ2 : 2 ≤ δ := by omega
                  have hn_le_m : n ≤ m := by
                    have : 2 * n ≤ δ * n := Nat.mul_le_mul_right n hδ2
                    omega
                  have hmul : δ * (n - 1) + δ = δ * n := by
                    rw [Nat.mul_sub_left_distrib, Nat.mul_one]
                    have : δ ≤ δ * n := Nat.le_mul_of_pos_right δ (by omega)
                    omega
                  have hlin : (δ + 1) * (n - 1) = δ * (n - 1) + (n - 1) := by ring
                  omega
              omega
            obtain ⟨v, -, hv_not_forb⟩ := Finset.exists_mem_notMem_of_card_lt_card hForb_lt
            have hv_not_Im : v ∉ Im' := fun h => hv_not_forb (Finset.mem_union_left _ h)
            have hv_not_nb : ∀ x : S', H.Adj u x.1 → ¬ C.Adj (f' x) v := by
              intro x hux hadj
              apply hv_not_forb
              apply Finset.mem_union_right
              rw [Finset.mem_biUnion]
              refine ⟨x, ?_, (SimpleGraph.mem_neighborFinset C (f' x) v).mpr hadj⟩
              simp [N_u, hux]
            let f : W → V := fun w =>
              if hw : w = u then v else f' ⟨w, Finset.mem_erase.mpr ⟨hw, Finset.mem_univ w⟩⟩
            refine ⟨⟨⟨f, ?_⟩, ?_⟩⟩
            · intro w₁ w₂ h12
              have hne : w₁ ≠ w₂ := H.ne_of_adj h12
              by_cases hw₁ : w₁ = u
              · subst hw₁
                have hw₂ : w₂ ≠ w₁ := hne.symm
                dsimp only [f]
                rw [dif_pos rfl, dif_neg hw₂]
                rw [SimpleGraph.compl_adj]
                refine ⟨?_, fun hadj => hv_not_nb ⟨w₂, Finset.mem_erase.mpr ⟨hw₂, Finset.mem_univ _⟩⟩
                  h12 ((C.adj_comm _ _).mp hadj)⟩
                intro heq
                exact hv_not_Im (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, heq.symm⟩)
              · by_cases hw₂ : w₂ = u
                · subst hw₂
                  dsimp only [f]
                  rw [dif_neg hw₁, dif_pos rfl]
                  rw [SimpleGraph.compl_adj]
                  refine ⟨?_, fun hadj => hv_not_nb ⟨w₁, Finset.mem_erase.mpr ⟨hw₁, Finset.mem_univ _⟩⟩
                    ((H.adj_comm _ _).mp h12) hadj⟩
                  intro heq
                  exact hv_not_Im (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, heq⟩)
                · dsimp only [f]
                  rw [dif_neg hw₁, dif_neg hw₂]
                  exact f'.toHom.map_rel (a := ⟨w₁, Finset.mem_erase.mpr ⟨hw₁, Finset.mem_univ _⟩⟩)
                    (b := ⟨w₂, Finset.mem_erase.mpr ⟨hw₂, Finset.mem_univ _⟩⟩) h12
            · intro w₁ w₂ hfeq
              change f w₁ = f w₂ at hfeq
              by_cases hw₁ : w₁ = u <;> by_cases hw₂ : w₂ = u
              · exact hw₁.trans hw₂.symm
              · dsimp only [f] at hfeq
                rw [dif_pos hw₁, dif_neg hw₂] at hfeq
                exact absurd (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, hfeq.symm⟩) hv_not_Im
              · dsimp only [f] at hfeq
                rw [dif_neg hw₁, dif_pos hw₂] at hfeq
                exact absurd (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, hfeq⟩) hv_not_Im
              · dsimp only [f] at hfeq
                rw [dif_neg hw₁, dif_neg hw₂] at hfeq
                exact congrArg Subtype.val (f'.injective hfeq)

@[category API, AMS 5]
private theorem ramsey_C3_le_three_mul {V W : Type*} [Fintype V] [Fintype W]
    (C : SimpleGraph V) (H : SimpleGraph W) [DecidableRel H.Adj]
    (hnoiso : ∀ v, 0 < H.degree v) (hm : 1 ≤ H.edgeSet.ncard)
    (hcard : 3 * H.edgeSet.ncard ≤ Fintype.card V) :
    (SimpleGraph.cycleGraph 3).IsContained C ∨ H.IsContained Cᶜ :=
  ramsey_C3_le_three_mul_aux H.edgeSet.ncard hm C H hnoiso rfl hcard

/-
### 3. Ramsey bound R(C_ℓ, C_3) ≤ 3ℓ - 2
-/

@[category API, AMS 5]
private theorem ramsey_cycle_C3 {V : Type*} [Fintype V] (C : SimpleGraph V) {ℓ : ℕ}
    (hℓ : 3 ≤ ℓ) (hcard : 3 * ℓ - 2 ≤ Fintype.card V) :
    (SimpleGraph.cycleGraph ℓ).IsContained C ∨ (SimpleGraph.cycleGraph 3).IsContained Cᶜ := by
  classical
  by_cases hC3 : (SimpleGraph.cycleGraph 3).IsContained Cᶜ
  · exact Or.inr hC3
  left
  let M : V → Finset V := fun v => Finset.univ.filter (fun w => w ≠ v ∧ ¬ C.Adj v w)
  have hM_clique : ∀ v : V, ∀ x ∈ M v, ∀ y ∈ M v, x ≠ y → C.Adj x y := by
    intro v x hx y hy hxy
    by_contra hnotadj
    simp only [M, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    have h1 : Cᶜ.Adj v x := by rw [SimpleGraph.compl_adj]; exact ⟨hx.1.symm, hx.2⟩
    have h2 : Cᶜ.Adj x y := by rw [SimpleGraph.compl_adj]; exact ⟨hxy, hnotadj⟩
    have h3 : Cᶜ.Adj y v := by
      rw [SimpleGraph.compl_adj]
      exact ⟨hy.1, fun h => hy.2 ((C.adj_comm _ _).mp h)⟩
    exact hC3 (cycleGraph_three_isContained_of_triangle h1 h2 h3)
  by_cases hbigM : ∃ v : V, ℓ ≤ (M v).card
  · obtain ⟨v, hv⟩ := hbigM
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hv
    let eS := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hScard] : Fintype.card S = ℓ)
    let f : Fin ℓ → V := fun i => (eS.symm i).1
    refine cycleGraph_isContained_of_cycle' hℓ f
      (fun i j hij => eS.symm.injective (Subtype.ext hij)) ?_
    intro i
    have hne : (i : Fin ℓ) ≠ ⟨(i.1 + 1) % ℓ, Nat.mod_lt _ (by omega)⟩ := by
      intro h
      have hv := congrArg Fin.val h
      dsimp only at hv
      have hi := i.2
      by_cases hlast : i.1 + 1 < ℓ
      · rw [Nat.mod_eq_of_lt hlast] at hv; omega
      · have : i.1 + 1 = ℓ := by omega
        rw [this, Nat.mod_self] at hv; omega
    exact hM_clique v _ (hSsub (eS.symm i).2) _ (hSsub (eS.symm _).2)
      (fun heq => hne (eS.symm.injective (Subtype.ext heq)))
  · push Not at hbigM
    have hdeg : ∀ v : V, Fintype.card V - ℓ ≤ (C.neighborFinset v).card := by
      intro v
      have hMle : (M v).card ≤ ℓ - 1 := by have := hbigM v; omega
      have hpart : (Finset.univ : Finset V) = insert v (C.neighborFinset v ∪ M v) := by
        ext w
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union,
          SimpleGraph.mem_neighborFinset, M, Finset.mem_filter, true_and, true_iff]
        by_cases hwv : w = v
        · exact Or.inl hwv
        · by_cases hadj : C.Adj v w
          · exact Or.inr (Or.inl hadj)
          · exact Or.inr (Or.inr ⟨hwv, hadj⟩)
      have hcard_le : Fintype.card V ≤ 1 + (C.neighborFinset v).card + (M v).card := by
        have h1 : Fintype.card V = (insert v (C.neighborFinset v ∪ M v)).card := by
          rw [← hpart, Finset.card_univ]
        have h2 : (insert v (C.neighborFinset v ∪ M v)).card ≤
            (C.neighborFinset v ∪ M v).card + 1 := Finset.card_insert_le _ _
        have h3 : (C.neighborFinset v ∪ M v).card ≤ (C.neighborFinset v).card + (M v).card :=
          Finset.card_union_le _ _
        omega
      omega
    have hpath : ∀ k : ℕ, 1 ≤ k → k ≤ ℓ - 1 →
        ∃ f : Fin k → V, Function.Injective f ∧
          ∀ i : ℕ, (hi : i + 1 < k) → C.Adj (f ⟨i, by omega⟩) (f ⟨i + 1, hi⟩) := by
      intro k hk1 hkℓ
      induction k with
      | zero => omega
      | succ k ih =>
        by_cases hk0 : k = 0
        · subst hk0
          have hpos : 0 < (Finset.univ : Finset V).card := by rw [Finset.card_univ]; omega
          obtain ⟨v₀, -⟩ := Finset.card_pos.mp hpos
          refine ⟨fun _ => v₀, ?_, ?_⟩
          · intro a b _; exact Fin.ext (by omega)
          · intro i hi; omega
        · obtain ⟨f, hfinj, hfadj⟩ := ih (by omega) (by omega)
          let prev := f ⟨k - 1, by omega⟩
          let used : Finset V := Finset.univ.image f
          have hused_card : used.card ≤ k := by
            calc used.card ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_image_le
              _ = k := by simp
          have hnb_gt : used.card < (C.neighborFinset prev).card := by
            have := hdeg prev
            omega
          obtain ⟨w, hw_nb, hw_not_used⟩ :=
            Finset.exists_mem_notMem_of_card_lt_card hnb_gt
          have hwadj : C.Adj prev w := (SimpleGraph.mem_neighborFinset C prev w).mp hw_nb
          let f' : Fin (k + 1) → V := fun i =>
            if hi : i.1 < k then f ⟨i.1, hi⟩ else w
          refine ⟨f', ?_, ?_⟩
          · intro a b hab
            by_cases ha : a.1 < k <;> by_cases hb : b.1 < k
            · dsimp only [f'] at hab
              rw [dif_pos ha, dif_pos hb] at hab
              have hEq : (⟨a.1, ha⟩ : Fin k) = ⟨b.1, hb⟩ := hfinj hab
              exact Fin.ext (congrArg (Fin.val : Fin k → ℕ) hEq)
            · dsimp only [f'] at hab
              rw [dif_pos ha, dif_neg hb] at hab
              exact absurd (Finset.mem_image.mpr ⟨⟨a.1, ha⟩, Finset.mem_univ _, hab⟩) hw_not_used
            · dsimp only [f'] at hab
              rw [dif_neg ha, dif_pos hb] at hab
              exact absurd (Finset.mem_image.mpr ⟨⟨b.1, hb⟩, Finset.mem_univ _, hab.symm⟩) hw_not_used
            · exact Fin.ext (by omega)
          · intro i hi
            by_cases hik : i + 1 < k
            · dsimp only [f']
              rw [dif_pos (by omega : i < k), dif_pos hik]
              exact hfadj i hik
            · have hi_eq : i = k - 1 := by omega
              dsimp only [f']
              rw [dif_pos (by omega : i < k), dif_neg (by omega : ¬ (i + 1 < k))]
              convert hwadj using 2
              exact Fin.ext hi_eq
    obtain ⟨f, hfinj, hfadj⟩ := hpath (ℓ - 1) (by omega) (le_refl _)
    let A := C.neighborFinset (f ⟨0, by omega⟩)
    let B := C.neighborFinset (f ⟨ℓ - 2, by omega⟩)
    have hAB_card : ℓ - 2 ≤ (A ∩ B).card := by
      have h1 := Finset.card_inter_add_card_union A B
      have h2 : (A ∪ B).card ≤ Fintype.card V := by
        calc (A ∪ B).card ≤ (Finset.univ : Finset V).card := Finset.card_le_univ _
          _ = Fintype.card V := Finset.card_univ
      have hA : Fintype.card V - ℓ ≤ A.card := hdeg (f ⟨0, by omega⟩)
      have hB : Fintype.card V - ℓ ≤ B.card := hdeg (f ⟨ℓ - 2, by omega⟩)
      omega
    let MidIdx : Finset (Fin (ℓ - 1)) :=
      ((Finset.univ : Finset (Fin (ℓ - 1))).erase ⟨0, by omega⟩).erase ⟨ℓ - 2, by omega⟩
    let Mid : Finset V := MidIdx.image f
    have hMid_card : Mid.card ≤ ℓ - 3 := by
      have h0ne : (⟨ℓ - 2, by omega⟩ : Fin (ℓ - 1)) ≠ ⟨0, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      have hmem : (⟨ℓ - 2, by omega⟩ : Fin (ℓ - 1)) ∈
          (Finset.univ : Finset (Fin (ℓ - 1))).erase ⟨0, by omega⟩ :=
        Finset.mem_erase.mpr ⟨h0ne, Finset.mem_univ _⟩
      have hIdxCard : MidIdx.card = ℓ - 3 := by
        rw [Finset.card_erase_of_mem hmem, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fin]
        omega
      calc Mid.card ≤ MidIdx.card := Finset.card_image_le
        _ = ℓ - 3 := hIdxCard
    have hAB_gt : Mid.card < (A ∩ B).card := by omega
    obtain ⟨vlast, hvlast_AB, hvlast_not_Mid⟩ :=
      Finset.exists_mem_notMem_of_card_lt_card hAB_gt
    have hvlast_A : C.Adj (f ⟨0, by omega⟩) vlast :=
      (SimpleGraph.mem_neighborFinset C _ vlast).mp (Finset.mem_inter.mp hvlast_AB).1
    have hvlast_B : C.Adj (f ⟨ℓ - 2, by omega⟩) vlast :=
      (SimpleGraph.mem_neighborFinset C _ vlast).mp (Finset.mem_inter.mp hvlast_AB).2
    have hvlast_ne_f : ∀ i : Fin (ℓ - 1), f i ≠ vlast := by
      intro i hi
      by_cases hi0 : i.1 = 0
      · have hfi : i = ⟨0, by omega⟩ := Fin.ext hi0
        rw [hfi] at hi
        exact C.ne_of_adj hvlast_A hi
      · by_cases hilast : i.1 = ℓ - 2
        · have hfi : i = ⟨ℓ - 2, by omega⟩ := Fin.ext hilast
          rw [hfi] at hi
          exact C.ne_of_adj hvlast_B hi
        · apply hvlast_not_Mid
          refine Finset.mem_image.mpr ⟨i, ?_, hi⟩
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩
          · intro h; exact hilast (congrArg Fin.val h)
          · intro h; exact hi0 (congrArg Fin.val h)
    let g : Fin ℓ → V := fun i => if hi : i.1 < ℓ - 1 then f ⟨i.1, hi⟩ else vlast
    refine cycleGraph_isContained_of_cycle' hℓ g ?_ ?_
    · intro a b hab
      by_cases ha : a.1 < ℓ - 1 <;> by_cases hb : b.1 < ℓ - 1
      · dsimp only [g] at hab
        rw [dif_pos ha, dif_pos hb] at hab
        have hEq : (⟨a.1, ha⟩ : Fin (ℓ - 1)) = ⟨b.1, hb⟩ := hfinj hab
        exact Fin.ext (congrArg (Fin.val : Fin (ℓ - 1) → ℕ) hEq)
      · dsimp only [g] at hab
        rw [dif_pos ha, dif_neg hb] at hab
        exact absurd hab (hvlast_ne_f ⟨a.1, ha⟩)
      · dsimp only [g] at hab
        rw [dif_neg ha, dif_pos hb] at hab
        exact absurd hab.symm (hvlast_ne_f ⟨b.1, hb⟩)
      · exact Fin.ext (by omega)
    · intro i
      by_cases hi1 : i.1 + 1 < ℓ - 1
      · have hmod : (i.1 + 1) % ℓ = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
        dsimp only [g]
        rw [dif_pos (by omega : i.1 < ℓ - 1), dif_pos (by omega : (i.1 + 1) % ℓ < ℓ - 1)]
        convert hfadj i.1 hi1 using 2
        exact Fin.ext hmod
      · by_cases hi2 : i.1 = ℓ - 2
        · have hmod : (i.1 + 1) % ℓ = ℓ - 1 := by
            rw [Nat.mod_eq_of_lt (by omega)]; omega
          dsimp only [g]
          rw [dif_pos (by omega : i.1 < ℓ - 1), dif_neg (by omega : ¬ (i.1 + 1) % ℓ < ℓ - 1)]
          convert hvlast_B using 2
          exact Fin.ext hi2
        · have hi3 : i.1 = ℓ - 1 := by omega
          have hmod : (i.1 + 1) % ℓ = 0 := by
            have : i.1 + 1 = ℓ := by omega
            rw [this, Nat.mod_self]
          dsimp only [g]
          rw [dif_neg (by omega : ¬ i.1 < ℓ - 1), dif_pos (by omega : (i.1 + 1) % ℓ < ℓ - 1)]
          convert (C.adj_comm _ _).mp hvlast_A using 2
          exact Fin.ext hmod

/-
### 4. Second-neighborhood path bounds (`C_5`-free and `C_ℓ`-free for `ℓ ≥ 7`)
-/

@[category API, AMS 5]
private lemma pathGraph_adj_step {n : ℕ} {i : ℕ} (hi : i + 1 < n) :
    (SimpleGraph.pathGraph n).Adj ⟨i, by omega⟩ ⟨i + 1, hi⟩ := by
  rw [SimpleGraph.pathGraph_adj]
  left
  rfl

@[category API, AMS 5]
private theorem second_nbhd_no_P4_of_C5_free {V : Type*} (C : SimpleGraph V)
    (hC5 : ¬ (SimpleGraph.cycleGraph 5).IsContained C)
    (v : V) (U₁ Γ : Set V)
    (hU₁ : ∀ x ∈ U₁, C.Adj v x) (hvΓ : v ∉ Γ) (hdisj : Disjoint U₁ Γ)
    (hΓ : ∀ x ∈ Γ, ∃ x' ∈ U₁, C.Adj x x') :
    ¬ (SimpleGraph.pathGraph 4).IsContained (C.induce Γ) := by
  rintro ⟨f⟩
  let x : Fin 4 → V := fun i => (f i).1
  have hxΓ : ∀ i, x i ∈ Γ := fun i => (f i).2
  have hxinj : Function.Injective x := fun i j hij => f.injective (Subtype.ext hij)
  have hxadj : ∀ i : ℕ, (hi : i + 1 < 4) → C.Adj (x ⟨i, by omega⟩) (x ⟨i + 1, hi⟩) := by
    intro i hi
    exact f.toHom.map_rel (pathGraph_adj_step hi)
  have hvU₁ : v ∉ U₁ := fun hv => C.ne_of_adj (hU₁ v hv) rfl
  have hU₁_ne_Γ : ∀ a ∈ U₁, ∀ b ∈ Γ, a ≠ b := fun a ha b hb hab =>
    Set.disjoint_left.mp hdisj ha (hab ▸ hb)
  have hv_ne_Γ : ∀ b ∈ Γ, v ≠ b := fun b hb hvb => hvΓ (hvb ▸ hb)
  have hv_ne_U₁ : ∀ a ∈ U₁, v ≠ a := fun a ha hva => hvU₁ (hva ▸ ha)
  choose y hyU₁ hyadj using fun i : Fin 4 => hΓ (x i) (hxΓ i)
  have hstep_eq : ∀ i : ℕ, (hi : i + 1 < 4) → y ⟨i, by omega⟩ = y ⟨i + 1, hi⟩ := by
    intro i hi
    by_contra hne
    let g : Fin 5 → V := ![v, y ⟨i, by omega⟩, x ⟨i, by omega⟩, x ⟨i + 1, hi⟩, y ⟨i + 1, hi⟩]
    have hginj : Function.Injective g := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp only [g] at hab ⊢
      all_goals first
        | rfl
        | exact absurd hab (hv_ne_U₁ _ (hyU₁ _))
        | exact absurd hab.symm (hv_ne_U₁ _ (hyU₁ _))
        | exact absurd hab (hv_ne_Γ _ (hxΓ _))
        | exact absurd hab.symm (hv_ne_Γ _ (hxΓ _))
        | exact absurd hab (hU₁_ne_Γ _ (hyU₁ _) _ (hxΓ _))
        | exact absurd hab.symm (hU₁_ne_Γ _ (hyU₁ _) _ (hxΓ _))
        | exact absurd hab hne
        | exact absurd hab.symm hne
        | (have := congrArg Fin.val (hxinj hab); dsimp at this; omega)
    apply hC5
    refine cycleGraph_isContained_of_cycle' (by omega) g hginj ?_
    intro j
    fin_cases j
    · simpa [g] using hU₁ _ (hyU₁ ⟨i, by omega⟩)
    · simpa [g] using (C.adj_comm _ _).mp (hyadj ⟨i, by omega⟩)
    · simpa [g] using hxadj i hi
    · simpa [g] using hyadj ⟨i + 1, hi⟩
    · simpa [g] using (C.adj_comm _ _).mp (hU₁ _ (hyU₁ ⟨i + 1, hi⟩))
  have hy03 : y 0 = y 3 :=
    (hstep_eq 0 (by omega)).trans ((hstep_eq 1 (by omega)).trans (hstep_eq 2 (by omega)))
  let g : Fin 5 → V := ![y 0, x 0, x 1, x 2, x 3]
  have hginj : Function.Injective g := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp only [g] at hab ⊢
    all_goals first
      | rfl
      | exact absurd hab (hU₁_ne_Γ _ (hyU₁ _) _ (hxΓ _))
      | exact absurd hab.symm (hU₁_ne_Γ _ (hyU₁ _) _ (hxΓ _))
      | (have := congrArg Fin.val (hxinj hab); dsimp at this; omega)
  apply hC5
  refine cycleGraph_isContained_of_cycle' (by omega) g hginj ?_
  intro j
  fin_cases j
  · simpa [g] using (C.adj_comm _ _).mp (hyadj 0)
  · simpa [g] using hxadj 0 (by omega)
  · simpa [g] using hxadj 1 (by omega)
  · simpa [g] using hxadj 2 (by omega)
  · simpa [g, hy03] using hyadj 3

/-- Adjacent-pair predicate along a list. -/
private def IsAdjChain {V : Type*} (R : V → V → Prop) (L : List V) : Prop :=
  ∀ i : ℕ, (hi : i + 1 < L.length) → R (L[i]'(by omega)) (L[i + 1]'hi)

@[category API, AMS 5]
private lemma isAdjChain_singleton {V : Type*} {R : V → V → Prop} (a : V) :
    IsAdjChain R [a] := by
  intro i hi; simp at hi

@[category API, AMS 5]
private lemma isAdjChain_cons {V : Type*} {R : V → V → Prop} {a : V} {L : List V}
    (hL : IsAdjChain R L) (hhead : ∀ hne : 0 < L.length, R a (L[0]'hne)) :
    IsAdjChain R (a :: L) := by
  intro i hi
  cases i with
  | zero => exact hhead (by simp at hi; omega)
  | succ i =>
    simp only [List.getElem_cons_succ]
    exact hL i (by simp at hi; omega)

@[category API, AMS 5]
private lemma isAdjChain_append {V : Type*} {R : V → V → Prop} {L₁ L₂ : List V}
    (h₁ : IsAdjChain R L₁) (h₂ : IsAdjChain R L₂)
    (hbridge : ∀ (h₁ne : 0 < L₁.length) (h₂ne : 0 < L₂.length),
      R (L₁[L₁.length - 1]'(by omega)) (L₂[0]'h₂ne)) :
    IsAdjChain R (L₁ ++ L₂) := by
  intro i hi
  rw [List.length_append] at hi
  by_cases hlt : i + 1 < L₁.length
  · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
    exact h₁ i hlt
  · by_cases heq : i + 1 = L₁.length
    · have hi1 : i = L₁.length - 1 := by omega
      rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
      have hsub : i + 1 - L₁.length = 0 := by omega
      convert hbridge (by omega) (by omega) using 1
      · congr 1
      · congr 1
    · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
      have hidx : i + 1 - L₁.length = (i - L₁.length) + 1 := by omega
      convert h₂ (i - L₁.length) (by omega) using 1
      congr 1

@[category API, AMS 5]
private lemma cycleGraph_of_adjChain {V : Type*} {C : SimpleGraph V} {ℓ : ℕ} (hℓ : 3 ≤ ℓ)
    (L : List V) (hlen : L.length = ℓ) (hnodup : L.Nodup)
    (hchain : IsAdjChain C.Adj L)
    (hclose : C.Adj (L[ℓ - 1]'(by omega)) (L[0]'(by omega))) :
    (SimpleGraph.cycleGraph ℓ).IsContained C := by
  let f : Fin ℓ → V := fun i => L[i.1]'(by omega)
  refine cycleGraph_isContained_of_cycle' hℓ f ?_ ?_
  · intro a b hab
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp hab)
  · intro i
    have hi := i.2
    by_cases hlt : i.1 + 1 < ℓ
    · have hmod : (i.1 + 1) % ℓ = i.1 + 1 := Nat.mod_eq_of_lt hlt
      dsimp only [f]
      convert hchain i.1 (by omega) using 1
      congr 1
    · have hlast : i.1 = ℓ - 1 := by omega
      have hmod : (i.1 + 1) % ℓ = 0 := by
        have : i.1 + 1 = ℓ := by omega
        rw [this, Nat.mod_self]
      dsimp only [f]
      convert hclose using 1 <;> congr 1

private def ascSlice {V : Type*} {N : ℕ} (x : Fin N → V) (a b : ℕ) (hb : b < N) : List V :=
  (List.range (b + 1 - a)).attach.map (fun ⟨k, hk⟩ =>
    x ⟨a + k, by have := List.mem_range.mp hk; omega⟩)

private def descSlice {V : Type*} {N : ℕ} (x : Fin N → V) (a b : ℕ) (hb : b < N) : List V :=
  (List.range (b + 1 - a)).attach.map (fun ⟨k, hk⟩ =>
    x ⟨b - k, by have := List.mem_range.mp hk; omega⟩)

@[category API, AMS 5]
private lemma ascSlice_length {V : Type*} {N : ℕ} (x : Fin N → V) (a b : ℕ) (hb : b < N) :
    (ascSlice x a b hb).length = b + 1 - a := by
  simp [ascSlice]

@[category API, AMS 5]
private lemma descSlice_length {V : Type*} {N : ℕ} (x : Fin N → V) (a b : ℕ) (hb : b < N) :
    (descSlice x a b hb).length = b + 1 - a := by
  simp [descSlice]

@[category API, AMS 5]
private lemma ascSlice_getElem {V : Type*} {N : ℕ} (x : Fin N → V) (a b : ℕ) (hb : b < N)
    {k : ℕ} (hk : k < (ascSlice x a b hb).length) :
    (ascSlice x a b hb)[k] = x ⟨a + k, by rw [ascSlice_length] at hk; omega⟩ := by
  simp [ascSlice]

@[category API, AMS 5]
private lemma descSlice_getElem {V : Type*} {N : ℕ} (x : Fin N → V) (a b : ℕ) (hb : b < N)
    {k : ℕ} (hk : k < (descSlice x a b hb).length) :
    (descSlice x a b hb)[k] = x ⟨b - k, by rw [descSlice_length] at hk; omega⟩ := by
  simp [descSlice]

@[category API, AMS 5]
private lemma mem_ascSlice_iff {V : Type*} {N : ℕ} {x : Fin N → V}
    (a b : ℕ) (hb : b < N) (z : V) :
    z ∈ ascSlice x a b hb ↔ ∃ i : Fin N, a ≤ i.1 ∧ i.1 ≤ b ∧ x i = z := by
  simp only [ascSlice, List.mem_map, List.mem_attach, true_and, Subtype.exists]
  constructor
  · rintro ⟨k, hk, rfl⟩
    rw [List.mem_range] at hk
    refine ⟨⟨a + k, by omega⟩, ?_, ?_, rfl⟩
    · dsimp; omega
    · dsimp; omega
  · rintro ⟨i, hai, hib, rfl⟩
    refine ⟨i.1 - a, List.mem_range.mpr (by omega), ?_⟩
    congr 1
    apply Fin.ext
    dsimp
    omega

@[category API, AMS 5]
private lemma mem_descSlice_iff {V : Type*} {N : ℕ} {x : Fin N → V}
    (a b : ℕ) (hb : b < N) (z : V) :
    z ∈ descSlice x a b hb ↔ ∃ i : Fin N, a ≤ i.1 ∧ i.1 ≤ b ∧ x i = z := by
  simp only [descSlice, List.mem_map, List.mem_attach, true_and, Subtype.exists]
  constructor
  · rintro ⟨k, hk, rfl⟩
    rw [List.mem_range] at hk
    refine ⟨⟨b - k, by omega⟩, ?_, ?_, rfl⟩
    · dsimp; omega
    · dsimp; omega
  · rintro ⟨i, hai, hib, rfl⟩
    refine ⟨b - i.1, List.mem_range.mpr (by omega), ?_⟩
    congr 1
    apply Fin.ext
    dsimp
    omega

@[category API, AMS 5]
private lemma ascSlice_nodup {V : Type*} {N : ℕ} {x : Fin N → V} (hx : Function.Injective x)
    (a b : ℕ) (hb : b < N) : (ascSlice x a b hb).Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro i j hij
  dsimp only at hij
  rw [ascSlice_getElem, ascSlice_getElem] at hij
  have := congrArg Fin.val (hx hij)
  dsimp at this
  exact Fin.ext (by omega)

@[category API, AMS 5]
private lemma descSlice_nodup {V : Type*} {N : ℕ} {x : Fin N → V} (hx : Function.Injective x)
    (a b : ℕ) (hb : b < N) : (descSlice x a b hb).Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro i j hij
  dsimp only at hij
  rw [descSlice_getElem, descSlice_getElem] at hij
  have hi : i.1 < b + 1 - a := by simpa [descSlice_length] using i.2
  have hj : j.1 < b + 1 - a := by simpa [descSlice_length] using j.2
  have := congrArg Fin.val (hx hij)
  dsimp at this
  exact Fin.ext (by omega)

@[category API, AMS 5]
private theorem second_nbhd_no_P_succ_of_C_free {V : Type*} (C : SimpleGraph V)
    {ℓ : ℕ} (hℓ : 7 ≤ ℓ)
    (hCℓ : ¬ (SimpleGraph.cycleGraph ℓ).IsContained C)
    (v : V) (U₁ Γ : Set V)
    (hU₁ : ∀ x ∈ U₁, C.Adj v x) (hvΓ : v ∉ Γ) (hdisj : Disjoint U₁ Γ)
    (hΓ : ∀ x ∈ Γ, ∃ x' ∈ U₁, C.Adj x x') :
    ¬ (SimpleGraph.pathGraph (ℓ + 1)).IsContained (C.induce Γ) := by
  rintro ⟨f⟩
  let x : Fin (ℓ + 1) → V := fun i => (f i).1
  have hxΓ : ∀ i, x i ∈ Γ := fun i => (f i).2
  have hxinj : Function.Injective x := fun i j hij => f.injective (Subtype.ext hij)
  have hxadj : ∀ i : ℕ, (hi : i + 1 < ℓ + 1) → C.Adj (x ⟨i, by omega⟩) (x ⟨i + 1, hi⟩) := by
    intro i hi
    exact f.toHom.map_rel (pathGraph_adj_step hi)
  have hxadj_symm : ∀ i : ℕ, (hi : i + 1 < ℓ + 1) → C.Adj (x ⟨i + 1, hi⟩) (x ⟨i, by omega⟩) :=
    fun i hi => (C.adj_comm _ _).mp (hxadj i hi)
  have hvU₁ : v ∉ U₁ := fun hv => C.ne_of_adj (hU₁ v hv) rfl
  have hU₁_ne_Γ : ∀ a ∈ U₁, ∀ b ∈ Γ, a ≠ b := fun a ha b hb hab =>
    Set.disjoint_left.mp hdisj ha (hab ▸ hb)
  have hv_ne_Γ : ∀ b ∈ Γ, v ≠ b := fun b hb hvb => hvΓ (hvb ▸ hb)
  have hv_ne_U₁ : ∀ a ∈ U₁, v ≠ a := fun a ha hva => hvU₁ (hva ▸ ha)
  choose y hyU₁ hyadj using fun i : Fin (ℓ + 1) => hΓ (x i) (hxΓ i)
  have hasc_chain : ∀ a b (hb : b < ℓ + 1), IsAdjChain C.Adj (ascSlice x a b hb) := by
    intro a b hb i hi
    rw [ascSlice_length] at hi
    rw [ascSlice_getElem, ascSlice_getElem]
    convert hxadj (a + i) (by omega) using 2
    exact Fin.ext (by dsimp; omega)
  have hdesc_chain : ∀ a b (hb : b < ℓ + 1), IsAdjChain C.Adj (descSlice x a b hb) := by
    intro a b hb i hi
    rw [descSlice_length] at hi
    rw [descSlice_getElem, descSlice_getElem]
    convert hxadj_symm (b - (i + 1)) (by omega) using 2
    exact Fin.ext (by dsimp; omega)
  -- Type 1: for any a ≤ 4, y a = y (a + ℓ - 4)
  have htype1 : ∀ a : ℕ, (ha : a ≤ 4) →
      y ⟨a, by omega⟩ = y ⟨a + (ℓ - 4), by omega⟩ := by
    intro a ha
    by_contra hne
    let seg := ascSlice x a (a + (ℓ - 4)) (by omega)
    let L : List V := (v :: y ⟨a, by omega⟩ :: seg) ++ [y ⟨a + (ℓ - 4), by omega⟩]
    have hseg_len : seg.length = ℓ - 3 := by dsimp [seg]; rw [ascSlice_length]; omega
    have hlen : L.length = ℓ := by simp [L, hseg_len]; omega
    have hnodup : L.Nodup := by
      rw [List.nodup_append, List.nodup_cons, List.nodup_cons]
      refine ⟨⟨?_, ?_, ascSlice_nodup hxinj _ _ _⟩, List.nodup_singleton _, ?_⟩
      · simp only [List.mem_cons, not_or]
        refine ⟨hv_ne_U₁ _ (hyU₁ _), fun h => ?_⟩
        obtain ⟨i, _, _, hi⟩ := (mem_ascSlice_iff _ _ _ _).mp h
        exact hv_ne_Γ _ (hxΓ i) hi.symm
      · intro h
        obtain ⟨i, _, _, hi⟩ := (mem_ascSlice_iff _ _ _ _).mp h
        exact hU₁_ne_Γ _ (hyU₁ _) _ (hxΓ i) hi.symm
      · intro z₁ hz₁ z₂ hz₂ hEq
        subst hEq
        simp only [List.mem_singleton] at hz₂; subst hz₂
        simp only [List.mem_cons] at hz₁
        rcases hz₁ with h1 | h2 | h3
        · exact hv_ne_U₁ _ (hyU₁ _) h1.symm
        · exact hne h2.symm
        · obtain ⟨i, _, _, hi⟩ := (mem_ascSlice_iff _ _ _ _).mp h3
          exact hU₁_ne_Γ _ (hyU₁ _) _ (hxΓ i) hi.symm
    have hchain : IsAdjChain C.Adj L := by
      refine isAdjChain_append ?_ (isAdjChain_singleton _) ?_
      · refine isAdjChain_cons (isAdjChain_cons (hasc_chain _ _ _) ?_) ?_
        · intro _
          rw [ascSlice_getElem]
          simpa using (C.adj_comm _ _).mp (hyadj ⟨a, by omega⟩)
        · intro _; exact hU₁ _ (hyU₁ _)
      · intro _ _
        have hidx : (v :: y ⟨a, by omega⟩ :: seg).length - 1 = (ℓ - 4) + 2 := by
          simp [hseg_len]; omega
        simp only [hidx, List.getElem_cons_succ, List.getElem_cons_zero]
        rw [ascSlice_getElem]
        convert hyadj ⟨a + (ℓ - 4), by omega⟩ using 2
    have hclose : C.Adj (L[ℓ - 1]'(by omega)) (L[0]'(by omega)) := by
      have hLlast : L[ℓ - 1]'(by omega) = y ⟨a + (ℓ - 4), by omega⟩ := by
        dsimp only [L]
        rw [List.getElem_append_right (by simp [hseg_len]; omega)]
        simp
      have hL0 : L[0]'(by omega) = v := by simp [L]
      rw [hLlast, hL0]
      exact (C.adj_comm _ _).mp (hU₁ _ (hyU₁ _))
    exact hCℓ (cycleGraph_of_adjChain (by omega) L hlen hnodup hchain hclose)
  -- Type 2: for any a ≤ 2, y a ≠ y (a + ℓ - 2)
  have htype2 : ∀ a : ℕ, (ha : a ≤ 2) →
      y ⟨a, by omega⟩ ≠ y ⟨a + (ℓ - 2), by omega⟩ := by
    intro a ha heq
    let seg := ascSlice x a (a + (ℓ - 2)) (by omega)
    let L : List V := y ⟨a, by omega⟩ :: seg
    have hseg_len : seg.length = ℓ - 1 := by dsimp [seg]; rw [ascSlice_length]; omega
    have hlen : L.length = ℓ := by simp [L, hseg_len]; omega
    have hnodup : L.Nodup := by
      rw [List.nodup_cons]
      refine ⟨fun h => ?_, ascSlice_nodup hxinj _ _ _⟩
      obtain ⟨i, _, _, hi⟩ := (mem_ascSlice_iff _ _ _ _).mp h
      exact hU₁_ne_Γ _ (hyU₁ _) _ (hxΓ i) hi.symm
    have hchain : IsAdjChain C.Adj L := by
      refine isAdjChain_cons (hasc_chain _ _ _) ?_
      intro _
      rw [ascSlice_getElem]
      simpa using (C.adj_comm _ _).mp (hyadj ⟨a, by omega⟩)
    have hclose : C.Adj (L[ℓ - 1]'(by omega)) (L[0]'(by omega)) := by
      have hLlast : L[ℓ - 1]'(by omega) = x ⟨a + (ℓ - 2), by omega⟩ := by
        have : ℓ - 1 = (ℓ - 2) + 1 := by omega
        simp only [L, this, List.getElem_cons_succ, seg, ascSlice_getElem]
      have hL0 : L[0]'(by omega) = y ⟨a, by omega⟩ := rfl
      rw [hLlast, hL0, heq]
      exact hyadj ⟨a + (ℓ - 2), by omega⟩
    exact hCℓ (cycleGraph_of_adjChain (by omega) L hlen hnodup hchain hclose)
  -- Deduce the key equalities and inequalities on y 0..y 4.
  have hy0_eq : y ⟨0, by omega⟩ = y ⟨ℓ - 4, by omega⟩ := by
    simpa using htype1 0 (by omega)
  have hy1_eq : y ⟨1, by omega⟩ = y ⟨ℓ - 3, by omega⟩ := by
    convert htype1 1 (by omega) using 2; exact Fin.ext (by dsimp; omega)
  have hy2_eq : y ⟨2, by omega⟩ = y ⟨ℓ - 2, by omega⟩ := by
    convert htype1 2 (by omega) using 2; exact Fin.ext (by dsimp; omega)
  have hy3_eq : y ⟨3, by omega⟩ = y ⟨ℓ - 1, by omega⟩ := by
    convert htype1 3 (by omega) using 2; exact Fin.ext (by dsimp; omega)
  have hy4_eq : y ⟨4, by omega⟩ = y ⟨ℓ, by omega⟩ := by
    convert htype1 4 (by omega) using 2; exact Fin.ext (by dsimp; omega)
  have hy0_ne_2 : y ⟨0, by omega⟩ ≠ y ⟨2, by omega⟩ := by
    rw [hy2_eq]; simpa using htype2 0 (by omega)
  have hy1_ne_3 : y ⟨1, by omega⟩ ≠ y ⟨3, by omega⟩ := by
    rw [hy3_eq]
    intro h
    exact htype2 1 (by omega) (by convert h using 2; exact Fin.ext (by dsimp; omega))
  -- Reusable 2-segment no-v cycle builder: (A :: s₁) ++ (B :: s₂)
  have htwo_seg_no_v : ∀ (A B : V) (s₁ s₂ : List V),
      A ∈ U₁ → B ∈ U₁ → A ≠ B →
      s₁.Nodup → s₂.Nodup →
      (∀ z ∈ s₁, z ∈ Γ) → (∀ z ∈ s₂, z ∈ Γ) →
      (∀ z ∈ s₁, z ∉ s₂) →
      (hs₁pos : 0 < s₁.length) → (hs₂pos : 0 < s₂.length) →
      s₁.length + s₂.length + 2 = ℓ →
      IsAdjChain C.Adj s₁ → IsAdjChain C.Adj s₂ →
      C.Adj A (s₁[0]'hs₁pos) → C.Adj (s₁[s₁.length - 1]'(by omega)) B →
      C.Adj B (s₂[0]'hs₂pos) → C.Adj (s₂[s₂.length - 1]'(by omega)) A →
      False := by
    intro A B s₁ s₂ hAU₁ hBU₁ hAB hs₁n hs₂n hs₁Γ hs₂Γ hdisj12 hs₁pos hs₂pos hsum
      hs₁c hs₂c hAs₁ hs₁B hBs₂ hs₂A
    let L : List V := (A :: s₁) ++ (B :: s₂)
    have hlen : L.length = ℓ := by simp [L]; omega
    have hnodup : L.Nodup := by
      rw [List.nodup_append, List.nodup_cons, List.nodup_cons]
      refine ⟨⟨fun h => hU₁_ne_Γ A hAU₁ _ (hs₁Γ _ h) rfl, hs₁n⟩,
              ⟨fun h => hU₁_ne_Γ B hBU₁ _ (hs₂Γ _ h) rfl, hs₂n⟩, ?_⟩
      intro z₁ hz₁ z₂ hz₂ hEq
      subst hEq
      simp only [List.mem_cons] at hz₁ hz₂
      rcases hz₁ with h1 | hz₁ <;> rcases hz₂ with h2 | hz₂
      · exact hAB (h1.symm.trans h2)
      · exact hU₁_ne_Γ A hAU₁ _ (hs₂Γ _ hz₂) h1.symm
      · exact hU₁_ne_Γ B hBU₁ _ (hs₁Γ _ hz₁) h2.symm
      · exact hdisj12 z₁ hz₁ hz₂
    have hchain : IsAdjChain C.Adj L := by
      refine isAdjChain_append (isAdjChain_cons hs₁c (fun _ => hAs₁))
        (isAdjChain_cons hs₂c (fun _ => hBs₂)) ?_
      intro _ _
      have hidx : (A :: s₁).length - 1 = (s₁.length - 1) + 1 := by simp; omega
      simp only [hidx, List.getElem_cons_succ, List.getElem_cons_zero]
      exact hs₁B
    have hclose : C.Adj (L[ℓ - 1]'(by omega)) (L[0]'(by omega)) := by
      have hLlast : L[ℓ - 1]'(by omega) = s₂[s₂.length - 1]'(by omega) := by
        dsimp only [L]
        rw [List.getElem_append_right (by simp; omega)]
        have : ℓ - 1 - (A :: s₁).length = (s₂.length - 1) + 1 := by simp; omega
        simp only [this, List.getElem_cons_succ]
      have hL0 : L[0]'(by omega) = A := rfl
      rw [hLlast, hL0]
      exact hs₂A
    exact hCℓ (cycleGraph_of_adjChain (by omega) L hlen hnodup hchain hclose)
  -- Reusable 2-segment with-v cycle builder: (v :: A :: s₁) ++ (B :: s₂) ++ [D]
  have htwo_seg_with_v : ∀ (A B D : V) (s₁ s₂ : List V),
      A ∈ U₁ → B ∈ U₁ → D ∈ U₁ →
      A ≠ B → A ≠ D → B ≠ D →
      s₁.Nodup → s₂.Nodup →
      (∀ z ∈ s₁, z ∈ Γ) → (∀ z ∈ s₂, z ∈ Γ) →
      (∀ z ∈ s₁, z ∉ s₂) →
      (hs₁pos : 0 < s₁.length) → (hs₂pos : 0 < s₂.length) →
      s₁.length + s₂.length + 4 = ℓ →
      IsAdjChain C.Adj s₁ → IsAdjChain C.Adj s₂ →
      C.Adj A (s₁[0]'hs₁pos) → C.Adj (s₁[s₁.length - 1]'(by omega)) B →
      C.Adj B (s₂[0]'hs₂pos) → C.Adj (s₂[s₂.length - 1]'(by omega)) D →
      False := by
    intro A B D s₁ s₂ hAU₁ hBU₁ hDU₁ hAB hAD hBD hs₁n hs₂n hs₁Γ hs₂Γ hdisj12
      hs₁pos hs₂pos hsum hs₁c hs₂c hAs₁ hs₁B hBs₂ hs₂D
    let L₁ : List V := v :: A :: s₁
    let L₂ : List V := (B :: s₂) ++ [D]
    let L : List V := L₁ ++ L₂
    have hlen : L.length = ℓ := by simp [L, L₁, L₂]; omega
    have hnodup : L.Nodup := by
      dsimp only [L, L₁, L₂]
      rw [List.nodup_append, List.nodup_cons, List.nodup_cons, List.nodup_append, List.nodup_cons]
      refine ⟨⟨?_, fun h => hU₁_ne_Γ A hAU₁ _ (hs₁Γ _ h) rfl, hs₁n⟩,
              ⟨⟨fun h => hU₁_ne_Γ B hBU₁ _ (hs₂Γ _ h) rfl, hs₂n⟩, List.nodup_singleton _, ?_⟩, ?_⟩
      · simp only [List.mem_cons, not_or]
        exact ⟨hv_ne_U₁ A hAU₁, fun h => hv_ne_Γ _ (hs₁Γ _ h) rfl⟩
      · intro z₁ hz₁ z₂ hz₂ hEq
        subst hEq
        simp only [List.mem_singleton] at hz₂
        simp only [List.mem_cons] at hz₁
        rcases hz₁ with h | h
        · exact hBD (h.symm.trans hz₂)
        · exact hU₁_ne_Γ D hDU₁ _ (hs₂Γ _ h) hz₂.symm
      · intro z₁ hz₁ z₂ hz₂ hEq
        subst hEq
        simp only [List.mem_cons] at hz₁
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz₂
        rcases hz₁ with h1 | h1 | hz₁ <;> rcases hz₂ with (h2 | hz₂) | h2
        · exact hv_ne_U₁ B hBU₁ (h1.symm.trans h2)
        · exact hv_ne_Γ _ (hs₂Γ _ hz₂) h1.symm
        · exact hv_ne_U₁ D hDU₁ (h1.symm.trans h2)
        · exact hAB (h1.symm.trans h2)
        · exact hU₁_ne_Γ A hAU₁ _ (hs₂Γ _ hz₂) h1.symm
        · exact hAD (h1.symm.trans h2)
        · exact hU₁_ne_Γ B hBU₁ _ (hs₁Γ _ hz₁) h2.symm
        · exact hdisj12 z₁ hz₁ hz₂
        · exact hU₁_ne_Γ D hDU₁ _ (hs₁Γ _ hz₁) h2.symm
    have hchain₁ : IsAdjChain C.Adj L₁ :=
      isAdjChain_cons (isAdjChain_cons hs₁c (fun _ => hAs₁)) (fun _ => hU₁ A hAU₁)
    have hchain₂ : IsAdjChain C.Adj L₂ := by
      refine isAdjChain_append (isAdjChain_cons hs₂c (fun _ => hBs₂)) (isAdjChain_singleton D) ?_
      intro _ _
      have hidx : (B :: s₂).length - 1 = (s₂.length - 1) + 1 := by simp; omega
      simp only [hidx, List.getElem_cons_succ, List.getElem_cons_zero]
      exact hs₂D
    have hchain : IsAdjChain C.Adj L := by
      refine isAdjChain_append hchain₁ hchain₂ ?_
      intro _ _
      have hidx : L₁.length - 1 = (s₁.length - 1) + 2 := by simp [L₁]; omega
      simp only [L₁, L₂, hidx, List.getElem_cons_succ, List.cons_append, List.getElem_cons_zero]
      exact hs₁B
    have hclose : C.Adj (L[ℓ - 1]'(by omega)) (L[0]'(by omega)) := by
      have hLlast : L[ℓ - 1]'(by omega) = D := by
        dsimp only [L]
        rw [List.getElem_append_right (by simp [L₁]; omega)]
        dsimp only [L₂]
        rw [List.getElem_append_right (by simp [L₁]; omega)]
        simp
      have hL0 : L[0]'(by omega) = v := rfl
      rw [hLlast, hL0]
      exact (C.adj_comm _ _).mp (hU₁ D hDU₁)
    exact hCℓ (cycleGraph_of_adjChain (by omega) L hlen hnodup hchain hclose)
  -- Case 1: y 0 = y 4 -> (y0 :: asc(0, 2)) ++ (y2 :: desc(4, ℓ - 2))
  by_cases hy04 : y ⟨0, by omega⟩ = y ⟨4, by omega⟩
  · let s₁ := ascSlice x 0 2 (by omega)
    let s₂ := descSlice x 4 (ℓ - 2) (by omega)
    exact htwo_seg_no_v (y ⟨0, by omega⟩) (y ⟨2, by omega⟩) s₁ s₂
      (hyU₁ _) (hyU₁ _) hy0_ne_2
      (ascSlice_nodup hxinj _ _ _) (descSlice_nodup hxinj _ _ _)
      (fun z hz => by obtain ⟨i, _, _, rfl⟩ := (mem_ascSlice_iff _ _ _ _).mp hz; exact hxΓ i)
      (fun z hz => by obtain ⟨i, _, _, rfl⟩ := (mem_descSlice_iff _ _ _ _).mp hz; exact hxΓ i)
      (fun z hz1 hz2 => by
        obtain ⟨i, _, hi2, rfl⟩ := (mem_ascSlice_iff _ _ _ _).mp hz1
        obtain ⟨j, hj1, _, hj⟩ := (mem_descSlice_iff _ _ _ _).mp hz2
        have := congrArg Fin.val (hxinj hj.symm); omega)
      (by simp [s₁, ascSlice_length]) (by simp [s₂, descSlice_length]; omega)
      (by simp [s₁, s₂, ascSlice_length, descSlice_length]; omega)
      (hasc_chain _ _ _) (hdesc_chain _ _ _)
      (by simp only [s₁, ascSlice_getElem]; simpa using (C.adj_comm _ _).mp (hyadj ⟨0, by omega⟩))
      (by
        simp only [s₁, ascSlice_getElem]
        convert hyadj ⟨2, by omega⟩ using 2
        apply Fin.ext; dsimp; rw [ascSlice_length])
      (by
        simp only [s₂, descSlice_getElem]
        rw [hy2_eq]
        simpa using (C.adj_comm _ _).mp (hyadj ⟨ℓ - 2, by omega⟩))
      (by
        simp only [s₂, descSlice_getElem]
        rw [hy04]
        convert hyadj ⟨4, by omega⟩ using 2
        apply Fin.ext; dsimp; rw [descSlice_length]; omega)
  -- Case 2: y 1 ∉ {y 0, y 4} -> (v :: y0 :: asc(0, 1)) ++ (y1 :: desc(4, ℓ - 3)) ++ [y4]
  by_cases hy1 : y ⟨1, by omega⟩ ≠ y ⟨0, by omega⟩ ∧ y ⟨1, by omega⟩ ≠ y ⟨4, by omega⟩
  · have hℓ8 : 8 ≤ ℓ := by
      by_contra h7
      have hℓeq : ℓ = 7 := by omega
      subst hℓeq
      exact hy1.2 hy1_eq
    let s₁ := ascSlice x 0 1 (by omega)
    let s₂ := descSlice x 4 (ℓ - 3) (by omega)
    exact htwo_seg_with_v (y ⟨0, by omega⟩) (y ⟨1, by omega⟩) (y ⟨4, by omega⟩) s₁ s₂
      (hyU₁ _) (hyU₁ _) (hyU₁ _) hy1.1.symm hy04 hy1.2
      (ascSlice_nodup hxinj _ _ _) (descSlice_nodup hxinj _ _ _)
      (fun z hz => by obtain ⟨i, _, _, rfl⟩ := (mem_ascSlice_iff _ _ _ _).mp hz; exact hxΓ i)
      (fun z hz => by obtain ⟨i, _, _, rfl⟩ := (mem_descSlice_iff _ _ _ _).mp hz; exact hxΓ i)
      (fun z hz1 hz2 => by
        obtain ⟨i, _, hi2, rfl⟩ := (mem_ascSlice_iff _ _ _ _).mp hz1
        obtain ⟨j, hj1, _, hj⟩ := (mem_descSlice_iff _ _ _ _).mp hz2
        have := congrArg Fin.val (hxinj hj.symm); omega)
      (by simp [s₁, ascSlice_length]) (by simp [s₂, descSlice_length]; omega)
      (by simp [s₁, s₂, ascSlice_length, descSlice_length]; omega)
      (hasc_chain _ _ _) (hdesc_chain _ _ _)
      (by simp only [s₁, ascSlice_getElem]; simpa using (C.adj_comm _ _).mp (hyadj ⟨0, by omega⟩))
      (by
        simp only [s₁, ascSlice_getElem]
        convert hyadj ⟨1, by omega⟩ using 2
        apply Fin.ext; dsimp; rw [ascSlice_length])
      (by
        simp only [s₂, descSlice_getElem]
        rw [hy1_eq]
        simpa using (C.adj_comm _ _).mp (hyadj ⟨ℓ - 3, by omega⟩))
      (by
        simp only [s₂, descSlice_getElem]
        convert hyadj ⟨4, by omega⟩ using 2
        apply Fin.ext; dsimp; rw [descSlice_length]; omega)
  -- Case 3: y 3 ∉ {y 0, y 4} -> (v :: y4 :: desc(ℓ - 1, ℓ)) ++ (y3 :: asc(3, ℓ - 4)) ++ [y0]
  by_cases hy3 : y ⟨3, by omega⟩ ≠ y ⟨0, by omega⟩ ∧ y ⟨3, by omega⟩ ≠ y ⟨4, by omega⟩
  · have hℓ8 : 8 ≤ ℓ := by
      by_contra h7
      have hℓeq : ℓ = 7 := by omega
      subst hℓeq
      exact hy3.1 hy0_eq.symm
    let s₁ := descSlice x (ℓ - 1) ℓ (by omega)
    let s₂ := ascSlice x 3 (ℓ - 4) (by omega)
    exact htwo_seg_with_v (y ⟨4, by omega⟩) (y ⟨3, by omega⟩) (y ⟨0, by omega⟩) s₁ s₂
      (hyU₁ _) (hyU₁ _) (hyU₁ _) hy3.2.symm (Ne.symm hy04) hy3.1
      (descSlice_nodup hxinj _ _ _) (ascSlice_nodup hxinj _ _ _)
      (fun z hz => by obtain ⟨i, _, _, rfl⟩ := (mem_descSlice_iff _ _ _ _).mp hz; exact hxΓ i)
      (fun z hz => by obtain ⟨i, _, _, rfl⟩ := (mem_ascSlice_iff _ _ _ _).mp hz; exact hxΓ i)
      (fun z hz1 hz2 => by
        obtain ⟨i, hi1, _, rfl⟩ := (mem_descSlice_iff _ _ _ _).mp hz1
        obtain ⟨j, _, hj2, hj⟩ := (mem_ascSlice_iff _ _ _ _).mp hz2
        have := congrArg Fin.val (hxinj hj.symm); omega)
      (by simp [s₁, descSlice_length]) (by simp [s₂, ascSlice_length]; omega)
      (by simp [s₁, s₂, ascSlice_length, descSlice_length]; omega)
      (hdesc_chain _ _ _) (hasc_chain _ _ _)
      (by
        simp only [s₁, descSlice_getElem]
        rw [hy4_eq]
        simpa using (C.adj_comm _ _).mp (hyadj ⟨ℓ, by omega⟩))
      (by
        simp only [s₁, descSlice_getElem]
        rw [hy3_eq]
        convert hyadj ⟨ℓ - 1, by omega⟩ using 2
        apply Fin.ext; dsimp; rw [descSlice_length]; omega)
      (by simp only [s₂, ascSlice_getElem]; simpa using (C.adj_comm _ _).mp (hyadj ⟨3, by omega⟩))
      (by
        simp only [s₂, ascSlice_getElem]
        rw [hy0_eq]
        convert hyadj ⟨ℓ - 4, by omega⟩ using 2
        apply Fin.ext; dsimp; rw [ascSlice_length]; omega)
  -- Remaining case: (y 1 = y 0 ∨ y 1 = y 4) ∧ (y 3 = y 0 ∨ y 3 = y 4) ∧ y 1 ≠ y 3
  have hy1_cases : y ⟨1, by omega⟩ = y ⟨0, by omega⟩ ∨ y ⟨1, by omega⟩ = y ⟨4, by omega⟩ := by
    by_contra h; push Not at h; exact hy1 h
  have hy3_cases : y ⟨3, by omega⟩ = y ⟨0, by omega⟩ ∨ y ⟨3, by omega⟩ = y ⟨4, by omega⟩ := by
    by_contra h; push Not at h; exact hy3 h
  rcases hy1_cases with hy10 | hy14 <;> rcases hy3_cases with hy30 | hy34
  · exact hy1_ne_3 (hy10.trans hy30.symm)
  · -- Subcase 6b: y 1 = y 0 and y 3 = y 4 -> (y0 :: asc(0, 3)) ++ (y4 :: asc(4, ℓ - 3))
    have hℓ8 : 8 ≤ ℓ := by
      by_contra h7
      have hℓeq : ℓ = 7 := by omega
      subst hℓeq
      exact hy04 (hy10.symm.trans hy1_eq)
    let s₁ := ascSlice x 0 3 (by omega)
    let s₂ := ascSlice x 4 (ℓ - 3) (by omega)
    exact htwo_seg_no_v (y ⟨0, by omega⟩) (y ⟨4, by omega⟩) s₁ s₂
      (hyU₁ _) (hyU₁ _) hy04
      (ascSlice_nodup hxinj _ _ _) (ascSlice_nodup hxinj _ _ _)
      (fun z hz => by obtain ⟨i, _, _, rfl⟩ := (mem_ascSlice_iff _ _ _ _).mp hz; exact hxΓ i)
      (fun z hz => by obtain ⟨i, _, _, rfl⟩ := (mem_ascSlice_iff _ _ _ _).mp hz; exact hxΓ i)
      (fun z hz1 hz2 => by
        obtain ⟨i, _, hi2, rfl⟩ := (mem_ascSlice_iff _ _ _ _).mp hz1
        obtain ⟨j, hj1, _, hj⟩ := (mem_ascSlice_iff _ _ _ _).mp hz2
        have := congrArg Fin.val (hxinj hj.symm); omega)
      (by simp [s₁, ascSlice_length]) (by simp [s₂, ascSlice_length]; omega)
      (by simp [s₁, s₂, ascSlice_length]; omega)
      (hasc_chain _ _ _) (hasc_chain _ _ _)
      (by simp only [s₁, ascSlice_getElem]; simpa using (C.adj_comm _ _).mp (hyadj ⟨0, by omega⟩))
      (by
        simp only [s₁, ascSlice_getElem]
        rw [← hy34]
        convert hyadj ⟨3, by omega⟩ using 2
        apply Fin.ext; dsimp; rw [ascSlice_length])
      (by simp only [s₂, ascSlice_getElem]; simpa using (C.adj_comm _ _).mp (hyadj ⟨4, by omega⟩))
      (by
        simp only [s₂, ascSlice_getElem]
        rw [← hy10, hy1_eq]
        convert hyadj ⟨ℓ - 3, by omega⟩ using 2
        apply Fin.ext; dsimp; rw [ascSlice_length]; omega)
  · -- Subcase 6a: y 1 = y 4 and y 3 = y 0 -> (y0 :: asc(0, 1)) ++ (y4 :: asc(4, ℓ - 1))
    let s₁ := ascSlice x 0 1 (by omega)
    let s₂ := ascSlice x 4 (ℓ - 1) (by omega)
    exact htwo_seg_no_v (y ⟨0, by omega⟩) (y ⟨4, by omega⟩) s₁ s₂
      (hyU₁ _) (hyU₁ _) hy04
      (ascSlice_nodup hxinj _ _ _) (ascSlice_nodup hxinj _ _ _)
      (fun z hz => by obtain ⟨i, _, _, rfl⟩ := (mem_ascSlice_iff _ _ _ _).mp hz; exact hxΓ i)
      (fun z hz => by obtain ⟨i, _, _, rfl⟩ := (mem_ascSlice_iff _ _ _ _).mp hz; exact hxΓ i)
      (fun z hz1 hz2 => by
        obtain ⟨i, _, hi2, rfl⟩ := (mem_ascSlice_iff _ _ _ _).mp hz1
        obtain ⟨j, hj1, _, hj⟩ := (mem_ascSlice_iff _ _ _ _).mp hz2
        have := congrArg Fin.val (hxinj hj.symm); omega)
      (by simp [s₁, ascSlice_length]) (by simp [s₂, ascSlice_length]; omega)
      (by simp [s₁, s₂, ascSlice_length]; omega)
      (hasc_chain _ _ _) (hasc_chain _ _ _)
      (by simp only [s₁, ascSlice_getElem]; simpa using (C.adj_comm _ _).mp (hyadj ⟨0, by omega⟩))
      (by
        simp only [s₁, ascSlice_getElem]
        rw [← hy14]
        convert hyadj ⟨1, by omega⟩ using 2
        apply Fin.ext; dsimp; rw [ascSlice_length])
      (by simp only [s₂, ascSlice_getElem]; simpa using (C.adj_comm _ _).mp (hyadj ⟨4, by omega⟩))
      (by
        simp only [s₂, ascSlice_getElem]
        rw [← hy30, hy3_eq]
        convert hyadj ⟨ℓ - 1, by omega⟩ using 2
        apply Fin.ext; dsimp; rw [ascSlice_length]; omega)
  · exact hy1_ne_3 (hy14.trans hy34.symm)

/-
### 5. Small-edges bipartition lemma
-/

@[category API, AMS 5]
private theorem exists_bipartition_small_edges {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hn : 3 ≤ Fintype.card W) (hm : 1 ≤ H.edgeSet.ncard) :
    ∃ S : Finset W, S.card = (Fintype.card W + 1) / 2 - 1 ∧
      4 * (H.induce (S : Set W)).edgeSet.ncard < H.edgeSet.ncard := by
  classical
  set n := Fintype.card W with hn_def
  set k := (n + 1) / 2 - 1 with hk_def
  set m := H.edgeSet.ncard with hm_def
  have hEdgeCard : H.edgeFinset.card = m := by
    rw [← edgeSet_ncard_eq_edgeFinset_card, hm_def]
  have hk_le_n : k ≤ n := by omega
  by_cases hk2 : k < 2
  · have hk1 : k = 1 := by omega
    have hpos : 0 < (Finset.univ : Finset W).card := by rw [Finset.card_univ]; omega
    obtain ⟨w, -⟩ := Finset.card_pos.mp hpos
    refine ⟨{w}, by simp [hk1], ?_⟩
    rw [induce_edgeSet_ncard_eq]
    have hempty : H.edgeFinset.filter (fun e => ∀ v ∈ e, v ∈ ({w} : Finset W)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro e he hmem
      rw [SimpleGraph.mem_edgeFinset] at he
      induction e using Sym2.ind with
      | _ x y =>
        have hx : x = w := Finset.mem_singleton.mp (hmem x (by simp))
        have hy : y = w := Finset.mem_singleton.mp (hmem y (by simp))
        exact H.ne_of_adj he (hx.trans hy.symm)
    rw [hempty, Finset.card_empty]
    omega
  · push Not at hk2
    let P : Finset (Finset W) := Finset.powersetCard k (Finset.univ : Finset W)
    have hP_card : P.card = n.choose k := by
      simp [P, Finset.card_powersetCard, Finset.card_univ, hn_def]
    have hsum : ∑ S ∈ P, (H.induce (S : Set W)).edgeSet.ncard = m * (n - 2).choose (k - 2) := by
      have h1 : ∑ S ∈ P, (H.induce (S : Set W)).edgeSet.ncard =
          ∑ S ∈ P, ∑ e ∈ H.edgeFinset, if ∀ v ∈ e, v ∈ S then 1 else 0 := by
        refine Finset.sum_congr rfl (fun S _ => ?_)
        rw [induce_edgeSet_ncard_eq, Finset.card_filter]
      rw [h1, Finset.sum_comm]
      have heach : ∀ e ∈ H.edgeFinset,
          (∑ S ∈ P, if ∀ v ∈ e, v ∈ S then 1 else 0) = (n - 2).choose (k - 2) := by
        intro e he
        rw [← Finset.card_filter]
        rw [SimpleGraph.mem_edgeFinset] at he
        induction e using Sym2.ind with
        | _ x y =>
          have hxy : x ≠ y := H.ne_of_adj he
          let U : Finset W := (Finset.univ.erase x).erase y
          have hU_card : U.card = n - 2 := by
            have hy_mem : y ∈ (Finset.univ : Finset W).erase x :=
              Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ y⟩
            rw [Finset.card_erase_of_mem hy_mem, Finset.card_erase_of_mem (Finset.mem_univ x),
              Finset.card_univ]
            omega
          have hbij : (P.filter (fun S => ∀ v ∈ s(x, y), v ∈ S)).card =
              (Finset.powersetCard (k - 2) U).card := by
            symm
            refine Finset.card_nbij (fun T => insert x (insert y T)) ?_ ?_ ?_
            · intro T hT
              rw [Finset.mem_coe, Finset.mem_powersetCard] at hT
              rcases hT with ⟨hTU, hTcard⟩
              have hxT : x ∉ T := fun hx => (Finset.mem_erase.mp (Finset.mem_erase.mp (hTU hx)).2).1 rfl
              have hyT : y ∉ T := fun hy => (Finset.mem_erase.mp (hTU hy)).1 rfl
              have hx_ins : x ∉ insert y T := by simp [hxy, hxT]
              rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard]
              refine ⟨⟨Finset.subset_univ _, ?_⟩, ?_⟩
              · rw [Finset.card_insert_of_notMem hx_ins, Finset.card_insert_of_notMem hyT, hTcard]
                omega
              · intro v hv
                rcases Sym2.mem_iff.mp hv with hv | hv
                · rw [hv]; exact Finset.mem_insert_self x _
                · rw [hv]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self y _)
            · intro T₁ hT₁ T₂ hT₂ hEq
              dsimp only at hEq
              rw [Finset.mem_coe, Finset.mem_powersetCard] at hT₁ hT₂
              have hx₁ : x ∉ T₁ := fun hx => (Finset.mem_erase.mp (Finset.mem_erase.mp (hT₁.1 hx)).2).1 rfl
              have hy₁ : y ∉ T₁ := fun hy => (Finset.mem_erase.mp (hT₁.1 hy)).1 rfl
              have hx₂ : x ∉ T₂ := fun hx => (Finset.mem_erase.mp (Finset.mem_erase.mp (hT₂.1 hx)).2).1 rfl
              have hy₂ : y ∉ T₂ := fun hy => (Finset.mem_erase.mp (hT₂.1 hy)).1 rfl
              ext z
              constructor <;> intro hz
              · have hz' : z ∈ insert x (insert y T₂) := by
                  rw [← hEq]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hz)
                simp only [Finset.mem_insert] at hz'
                rcases hz' with rfl | rfl | hz2
                · exact absurd hz hx₁
                · exact absurd hz hy₁
                · exact hz2
              · have hz' : z ∈ insert x (insert y T₁) := by
                  rw [hEq]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hz)
                simp only [Finset.mem_insert] at hz'
                rcases hz' with rfl | rfl | hz1
                · exact absurd hz hx₂
                · exact absurd hz hy₂
                · exact hz1
            · intro S hS
              rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard] at hS
              rcases hS with ⟨⟨_, hScard⟩, hSxy⟩
              have hxS : x ∈ S := hSxy x (by simp)
              have hyS : y ∈ S := hSxy y (by simp)
              let T := (S.erase x).erase y
              have hySx : y ∈ S.erase x := Finset.mem_erase.mpr ⟨hxy.symm, hyS⟩
              refine ⟨T, ?_, ?_⟩
              · rw [Finset.mem_coe, Finset.mem_powersetCard]
                refine ⟨?_, ?_⟩
                · intro z hz
                  simp only [T, U, Finset.mem_erase, Finset.mem_univ, and_true] at hz ⊢
                  exact ⟨hz.1, hz.2.1⟩
                · dsimp only [T]
                  rw [Finset.card_erase_of_mem hySx, Finset.card_erase_of_mem hxS, hScard]
                  omega
              · ext z
                simp only [T, Finset.mem_insert, Finset.mem_erase]
                constructor
                · rintro (rfl | rfl | ⟨_, _, hz⟩)
                  · exact hxS
                  · exact hyS
                  · exact hz
                · intro hz
                  by_cases hzx : z = x
                  · exact Or.inl hzx
                  · by_cases hzy : z = y
                    · exact Or.inr (Or.inl hzy)
                    · exact Or.inr (Or.inr ⟨hzy, hzx, hz⟩)
          rw [hbij, Finset.card_powersetCard, hU_card]
      rw [Finset.sum_congr rfl heach, Finset.sum_const, smul_eq_mul, hEdgeCard]
    have hbinom : n * (n - 1) * (n - 2).choose (k - 2) = k * (k - 1) * n.choose k := by
      have h1 : n * (n - 1).choose (k - 1) = k * n.choose k := by
        have := Nat.add_one_mul_choose_eq (n - 1) (k - 1)
        have hn1 : n - 1 + 1 = n := by omega
        have hk1 : k - 1 + 1 = k := by omega
        rw [hn1, hk1] at this
        linarith
      have h2 : (n - 1) * (n - 2).choose (k - 2) = (k - 1) * (n - 1).choose (k - 1) := by
        have := Nat.add_one_mul_choose_eq (n - 2) (k - 2)
        have hn2 : n - 2 + 1 = n - 1 := by omega
        have hk2' : k - 2 + 1 = k - 1 := by omega
        rw [hn2, hk2'] at this
        linarith
      calc n * (n - 1) * (n - 2).choose (k - 2)
          = n * ((n - 1) * (n - 2).choose (k - 2)) := by ring
        _ = n * ((k - 1) * (n - 1).choose (k - 1)) := by rw [h2]
        _ = (k - 1) * (n * (n - 1).choose (k - 1)) := by ring
        _ = (k - 1) * (k * n.choose k) := by rw [h1]
        _ = k * (k - 1) * n.choose k := by ring
    have h4k : 4 * (k * (k - 1)) < n * (n - 1) := by
      have h2k : 2 * k ≤ n - 1 := by omega
      have hmul : (2 * k) * (2 * k - 2) ≤ (n - 1) * (n - 1) :=
        Nat.mul_le_mul h2k (by omega)
      have hquad : 4 * (k * (k - 1)) = (2 * k) * (2 * k - 2) := by
        have : 2 * k - 2 = 2 * (k - 1) := by omega
        rw [this]; ring
      have hstrict : (n - 1) * (n - 1) < n * (n - 1) :=
        Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
      omega
    have hchoose_pos : 0 < n.choose k := Nat.choose_pos hk_le_n
    have hlt_sum : ∑ S ∈ P, 4 * (H.induce (S : Set W)).edgeSet.ncard < ∑ _S ∈ P, m := by
      rw [← Finset.mul_sum, hsum, Finset.sum_const, smul_eq_mul, hP_card]
      have hmul_lt : n * (n - 1) * (4 * (m * (n - 2).choose (k - 2))) <
          n * (n - 1) * (n.choose k * m) := by
        have hLHS : n * (n - 1) * (4 * (m * (n - 2).choose (k - 2))) =
            4 * (k * (k - 1)) * (m * n.choose k) := by
          calc n * (n - 1) * (4 * (m * (n - 2).choose (k - 2)))
              = 4 * m * (n * (n - 1) * (n - 2).choose (k - 2)) := by ring
            _ = 4 * m * (k * (k - 1) * n.choose k) := by rw [hbinom]
            _ = 4 * (k * (k - 1)) * (m * n.choose k) := by ring
        have hRHS : n * (n - 1) * (n.choose k * m) = n * (n - 1) * (m * n.choose k) := by ring
        rw [hLHS, hRHS]
        exact Nat.mul_lt_mul_of_pos_right h4k (Nat.mul_pos (by omega) hchoose_pos)
      exact Nat.lt_of_mul_lt_mul_left hmul_lt
    by_contra hall
    push Not at hall
    have hge : ∑ _S ∈ P, m ≤ ∑ S ∈ P, 4 * (H.induce (S : Set W)).edgeSet.ncard := by
      refine Finset.sum_le_sum (fun S hS => ?_)
      have hScard : S.card = k := (Finset.mem_powersetCard.mp hS).2
      exact hall S hScard
    omega

end


/- === Module3_WrapperAndHelpers.lean === -/

section

open SimpleGraph

/-- For `k ≥ 1`, `2 * k + 1 ≤ graphRamsey (cycleGraph (2 * k + 1)) (⊤ : SimpleGraph (Fin 2))`. -/
@[category API, AMS 5]
private theorem lower_bound_graphRamsey_K2 {k : ℕ} (_hk : 1 ≤ k) :
    2 * k + 1 ≤ SimpleGraph.graphRamsey (SimpleGraph.cycleGraph (2 * k + 1)) (⊤ : SimpleGraph (Fin 2)) := by
  unfold SimpleGraph.graphRamsey
  apply le_csInf
  · -- Nonemptiness: take n = 2 * k + 1
    refine ⟨2 * k + 1, fun C => ?_⟩
    by_cases htop : C = ⊤
    · left
      subst htop
      exact ⟨{ toHom := { toFun := id, map_rel' := fun h => (SimpleGraph.cycleGraph (2 * k + 1)).ne_of_adj h },
               injective' := Function.injective_id }⟩
    · right
      have hne : ∃ u v : Fin (2 * k + 1), u ≠ v ∧ ¬ C.Adj u v := by
        by_contra hall
        push Not at hall
        apply htop
        ext u v
        simp only [top_adj]
        exact ⟨C.ne_of_adj, hall u v⟩
      obtain ⟨u, v, huv, hnotadj⟩ := hne
      let f : Fin 2 → Fin (2 * k + 1) := fun i => if i = 0 then u else v
      have hinj : Function.Injective f := by
        intro a b hab
        fin_cases a <;> fin_cases b <;> simp [f] at hab ⊢
        · exact absurd hab huv
        · exact absurd hab.symm huv
      refine ⟨{
        toHom := {
          toFun := f
          map_rel' := by
            intro a b hab
            fin_cases a <;> fin_cases b <;> simp [top_adj] at hab
            · exact ⟨huv, hnotadj⟩
            · exact ⟨huv.symm, fun h => hnotadj ((C.adj_comm _ _).mp h)⟩ }
        injective' := hinj }⟩
  · -- Lower bound: any n in the Ramsey set satisfies 2 * k + 1 ≤ n
    intro n hn
    by_contra hlt
    push Not at hlt
    have hC := hn (⊤ : SimpleGraph (Fin n))
    rcases hC with ⟨⟨f, hfinj⟩⟩ | ⟨⟨g, _⟩⟩
    · have hcard : Fintype.card (Fin (2 * k + 1)) ≤ Fintype.card (Fin n) :=
        Fintype.card_le_of_injective f hfinj
      simp only [Fintype.card_fin] at hcard
      omega
    · have hadj : (⊤ : SimpleGraph (Fin 2)).Adj (0 : Fin 2) (1 : Fin 2) := by decide
      have hbot := g.map_rel' hadj
      simp at hbot

/-- Lower bound on any valid constant `C` in Erdős Problem 569: `2 * k + 1 ≤ C`. -/
@[category API, AMS 5]
private theorem lower_bound_C {k : ℕ} (hk : 1 ≤ k) {C : ℝ}
    (hC : ∀ (m : ℕ) (W : Type) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
      (∀ v, 0 < H.degree v) → H.edgeSet.ncard = m →
      (SimpleGraph.graphRamsey (SimpleGraph.cycleGraph (2 * k + 1)) H : ℝ) ≤ C * m) :
    (2 * k + 1 : ℝ) ≤ C := by
  have hdeg : ∀ v : Fin 2, 0 < (⊤ : SimpleGraph (Fin 2)).degree v := by
    intro v
    fin_cases v <;> decide
  have hedges : (⊤ : SimpleGraph (Fin 2)).edgeSet.ncard = 1 := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
    decide
  have h1 := hC 1 (Fin 2) (⊤ : SimpleGraph (Fin 2)) hdeg hedges
  simp only [Nat.cast_one, mul_one] at h1
  have h2 : (2 * k + 1 : ℝ) ≤
      (SimpleGraph.graphRamsey (SimpleGraph.cycleGraph (2 * k + 1)) (⊤ : SimpleGraph (Fin 2)) : ℝ) := by
    exact_mod_cast lower_bound_graphRamsey_K2 hk
  linarith

/-- Edge case `m = 0`: if `H` has no isolated vertices and `0` edges, `W` is empty and `R(G, H) = 0`. -/
@[category API, AMS 5]
private theorem graphRamsey_eq_zero_of_no_edges {α W : Type*} [Fintype α] [Fintype W]
    (G : SimpleGraph α) (H : SimpleGraph W) [DecidableRel H.Adj]
    (hnoiso : ∀ v, 0 < H.degree v) (hm0 : H.edgeSet.ncard = 0) :
    SimpleGraph.graphRamsey G H = 0 := by
  have hempty : IsEmpty W := by
    refine ⟨fun v => ?_⟩
    have hv := hnoiso v
    rw [SimpleGraph.degree, Finset.card_pos] at hv
    obtain ⟨w, hw⟩ := hv
    rw [SimpleGraph.mem_neighborFinset] at hw
    have hmem : s(v, w) ∈ H.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hw
    have hpos : 0 < H.edgeFinset.card := Finset.card_pos.mpr ⟨_, hmem⟩
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset] at hm0
    omega
  apply Nat.eq_zero_of_le_zero
  apply Nat.sInf_le
  intro C
  right
  exact ⟨{
    toHom := {
      toFun := fun v => hempty.elim v
      map_rel' := fun {v} => hempty.elim v }
    injective' := fun v => hempty.elim v }⟩

/-- Top-level `sInf` assembly from the Ramsey upper bound `R(C_{2k+1}, H) ≤ (2k + 1) * m`. -/
@[category API, AMS 5]
private theorem erdos_569_of_upper_bound
    (hupper : ∀ (k : ℕ) (_ : 1 ≤ k) (m : ℕ) (_ : 1 ≤ m)
      (W : Type) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
      (∀ v, 0 < H.degree v) → H.edgeSet.ncard = m →
      ∀ (C : SimpleGraph (Fin ((2 * k + 1) * m))),
        (SimpleGraph.cycleGraph (2 * k + 1)).IsContained C ∨ H.IsContained Cᶜ) :
    ∀ (k : ℕ) (_ : 1 ≤ k),
      sInf {C : ℝ | 0 < C ∧
        ∀ (m : ℕ) (W : Type) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
          (∀ v, 0 < H.degree v) →
          H.edgeSet.ncard = m →
          (SimpleGraph.graphRamsey (SimpleGraph.cycleGraph (2 * k + 1)) H : ℝ) ≤ C * m} =
        2 * k + 1 := by
  intro k hk
  let S : Set ℝ := {C : ℝ | 0 < C ∧
    ∀ (m : ℕ) (W : Type) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
      (∀ v, 0 < H.degree v) →
      H.edgeSet.ncard = m →
      (SimpleGraph.graphRamsey (SimpleGraph.cycleGraph (2 * k + 1)) H : ℝ) ≤ C * m}
  have hmem : ((2 * k + 1 : ℕ) : ℝ) ∈ S := by
    refine ⟨by positivity, ?_⟩
    intro m W _ H _ hnoiso hm
    rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · rw [graphRamsey_eq_zero_of_no_edges _ H hnoiso hm]
      simp
    · have hle : SimpleGraph.graphRamsey (SimpleGraph.cycleGraph (2 * k + 1)) H ≤ (2 * k + 1) * m :=
        Nat.sInf_le (hupper k hk m hmpos W H hnoiso hm)
      have hcast : (SimpleGraph.graphRamsey (SimpleGraph.cycleGraph (2 * k + 1)) H : ℝ) ≤
          (((2 * k + 1) * m : ℕ) : ℝ) := by exact_mod_cast hle
      simpa [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] using hcast
  have hlb : ∀ C ∈ S, (2 * k + 1 : ℝ) ≤ C := fun C hC => lower_bound_C hk hC.2
  have hmem' : (2 * k + 1 : ℝ) ∈ S := by simpa using hmem
  exact le_antisymm (csInf_le ⟨2 * k + 1, hlb⟩ hmem') (le_csInf ⟨2 * k + 1, hmem'⟩ hlb)

/-- A graph `H` on 3 vertices with `δ(H) ≥ 2` has 3 edges and is isomorphic to `cycleGraph 3`. -/
@[category API, AMS 5]
private theorem card_three_min_deg_two {W : Type*} [Fintype W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hcard : Fintype.card W = 3) (hδ : ∀ v, 2 ≤ H.degree v) :
    H.edgeSet.ncard = 3 ∧ Nonempty (H ≃g SimpleGraph.cycleGraph 3) := by
  classical
  have hadj : ∀ u v : W, H.Adj u v ↔ u ≠ v := by
    intro u v
    constructor
    · exact H.ne_of_adj
    · intro huv
      have herase : (Finset.univ.erase u).card = 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard]
      have hsub : H.neighborFinset u ⊆ Finset.univ.erase u := by
        intro w hw
        rw [SimpleGraph.mem_neighborFinset] at hw
        exact Finset.mem_erase.mpr ⟨(H.ne_of_adj hw).symm, Finset.mem_univ _⟩
      have heq : H.neighborFinset u = Finset.univ.erase u :=
        Finset.eq_of_subset_of_card_le hsub (by rw [herase]; exact hδ u)
      have hvmem : v ∈ H.neighborFinset u := by
        rw [heq]; exact Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ _⟩
      rwa [SimpleGraph.mem_neighborFinset] at hvmem
  have hdeg2 : ∀ v : W, H.degree v = 2 := by
    intro v
    have hle : H.degree v ≤ 2 := by
      have := H.degree_lt_card_verts v
      omega
    exact le_antisymm hle (hδ v)
  have hedges : H.edgeSet.ncard = 3 := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
    have hsum := H.sum_degrees_eq_twice_card_edges
    simp only [hdeg2, Finset.sum_const, Finset.card_univ, hcard, smul_eq_mul] at hsum
    omega
  refine ⟨hedges, ?_⟩
  let e : W ≃ Fin 3 := Fintype.equivFinOfCardEq hcard
  refine ⟨{
    toEquiv := e
    map_rel_iff' := by
      intro u v
      rw [SimpleGraph.cycleGraph_three_eq_top, SimpleGraph.top_adj, hadj]
      exact e.injective.ne_iff }⟩

/-- Extending a copy of the non-isolated induced subgraph of `H` to all of `H` when `|W| ≤ |V|`. -/
@[category API, AMS 5]
private theorem isContained_of_active_isContained {V W : Type*} [Fintype V] [Fintype W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (G : SimpleGraph V)
    (hcard : Fintype.card W ≤ Fintype.card V)
    (hact : (H.induce {w : W | 0 < H.degree w}).IsContained G) :
    H.IsContained G := by
  classical
  obtain ⟨f⟩ := hact
  let A : Finset W := Finset.univ.filter (fun w => 0 < H.degree w)
  let I : Finset W := Finset.univ \ A
  let img : Finset V := A.attach.image (fun x => f ⟨x.1, (Finset.mem_filter.mp x.2).2⟩)
  have himg_card : img.card = A.card := by
    rw [Finset.card_image_of_injective]
    · exact Finset.card_attach
    · intro x y hxy
      have hsub := f.injective hxy
      have hval : x.1 = y.1 := congrArg (fun z : {w : W // 0 < H.degree w} => z.1) hsub
      exact Subtype.ext hval
  have hrem : I.card ≤ (Finset.univ \ img).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
        Finset.card_sdiff_of_subset (Finset.subset_univ _),
        Finset.card_univ, Finset.card_univ, himg_card]
    have hAle : A.card ≤ Fintype.card W := Finset.card_le_univ A
    omega
  obtain ⟨R, hRsub, hRcard⟩ := Finset.exists_subset_card_eq hrem
  have hRdisj : Disjoint R img :=
    Finset.disjoint_left.mpr (fun x hxR hximg => (Finset.mem_sdiff.mp (hRsub hxR)).2 hximg)
  let g : I ≃ R := Fintype.equivOfCardEq (by simp [hRcard])
  let φ : W → V := fun w =>
    if hw : 0 < H.degree w then f ⟨w, hw⟩
    else (g ⟨w, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [A, hw]⟩⟩).1
  have hφ_inj : Function.Injective φ := by
    intro u v huv
    by_cases hu : 0 < H.degree u <;> by_cases hv : 0 < H.degree v
    · simp only [φ, hu, hv, ↓reduceDIte] at huv
      exact congrArg Subtype.val (f.injective huv)
    · exfalso
      simp only [φ, hu, hv, ↓reduceDIte] at huv
      have h1 : f ⟨u, hu⟩ ∈ img :=
        Finset.mem_image.mpr ⟨⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩⟩,
          Finset.mem_attach _ _, rfl⟩
      have hvI : v ∈ I := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [A, hv]⟩
      have h2 : (g ⟨v, hvI⟩).1 ∈ R := (g ⟨v, hvI⟩).2
      rw [huv] at h1
      exact Finset.disjoint_left.mp hRdisj h2 h1
    · exfalso
      simp only [φ, hu, hv, ↓reduceDIte] at huv
      have h1 : f ⟨v, hv⟩ ∈ img :=
        Finset.mem_image.mpr ⟨⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩,
          Finset.mem_attach _ _, rfl⟩
      have huI : u ∈ I := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [A, hu]⟩
      have h2 : (g ⟨u, huI⟩).1 ∈ R := (g ⟨u, huI⟩).2
      rw [← huv] at h1
      exact Finset.disjoint_left.mp hRdisj h2 h1
    · simp only [φ, hu, hv, ↓reduceDIte] at huv
      have := g.injective (Subtype.ext huv)
      exact congrArg Subtype.val this
  refine ⟨{
    toHom := {
      toFun := φ
      map_rel' := by
        intro u v huv
        have hu : 0 < H.degree u := by
          rw [SimpleGraph.degree, Finset.card_pos]
          exact ⟨v, (SimpleGraph.mem_neighborFinset H u v).mpr huv⟩
        have hv : 0 < H.degree v := by
          rw [SimpleGraph.degree, Finset.card_pos]
          exact ⟨u, (SimpleGraph.mem_neighborFinset H v u).mpr ((H.adj_comm _ _).mp huv)⟩
        simp only [φ, hu, hv, ↓reduceDIte]
        exact f.toHom.map_rel' huv }
    injective' := hφ_inj }⟩

/-- Pure-`ℕ` arithmetic contradiction for the `ℓ = 5` case in the main induction. -/
@[category API, AMS 5]
private theorem arith_contradiction_five {n m χ u₂ g : ℕ}
    (hn : 3 ≤ n) (hχ2 : 2 ≤ χ)
    (hm1 : 2 * n ≤ 2 * m)
    (hm2 : 3 ≤ χ → 2 * n + χ * (χ - 3) ≤ 2 * m)
    (hu₂ : u₂ + 1 ≤ m)
    (hg : g + 1 ≤ n + 2 * (χ - 1))
    (hsum : 4 * m + 1 ≤ 1 + (n / 2 + 1) + g + u₂) :
    False := by
  have h1 : 6 * m + 6 ≤ 3 * n + 4 * χ := by omega
  by_cases hχ3 : 3 ≤ χ
  · have h2 := hm2 hχ3
    set d := χ - 3 with hd
    have hχd : χ = d + 3 := by omega
    rw [hχd] at h1 h2
    have h3 : 3 * n + 3 * ((d + 3) * d) + 6 ≤ 4 * (d + 3) := by omega
    nlinarith
  · have hχeq : χ = 2 := by omega
    omega

/-- Pure-`ℕ` arithmetic contradiction for the `ℓ ≥ 7`, `n ≥ 4` case in the main induction. -/
@[category API, AMS 5]
private theorem arith_contradiction_ge_seven {ℓ n m χ u₂ g : ℕ}
    (hℓ : 7 ≤ ℓ) (hn : 4 ≤ n) (hχ2 : 2 ≤ χ) (hχn : χ ≤ n)
    (hm1 : 2 * n ≤ 2 * m)
    (hm2 : 3 ≤ χ → 2 * n + χ * (χ - 3) ≤ 2 * m)
    (hu₂ : 4 * u₂ + (ℓ - 1) ≤ (ℓ - 1) * m)
    (hg : g + 1 ≤ n + (ℓ - 1) * (χ - 1))
    (hsum : (ℓ - 1) * m + 1 ≤ 1 + (n / 2 + 1) + g + u₂) :
    False := by
  set L := ℓ - 1 with hLdef
  have hL6 : 6 ≤ L := by omega
  have h4sum : 4 * (L * m + 1) ≤ 4 + (2 * n + 4) + 4 * g + 4 * u₂ := by omega
  have hstep : 3 * L * m + L ≤ 6 * n + 4 * L * (χ - 1) := by nlinarith
  by_cases hχ3 : 3 ≤ χ
  · by_cases hχ4 : 4 ≤ χ
    · have h2 := hm2 hχ3
      have h12 : 12 * n ≤ 2 * L * n := by nlinarith
      have h6m : 6 * L * n + 3 * L * (χ * (χ - 3)) ≤ 6 * L * m := by nlinarith
      have hbound : L * (6 * n + 3 * (χ * (χ - 3)) + 2) ≤ L * (2 * n + 8 * (χ - 1)) := by
        nlinarith
      have hcancel : 6 * n + 3 * (χ * (χ - 3)) + 2 ≤ 2 * n + 8 * (χ - 1) :=
        Nat.le_of_mul_le_mul_left hbound (by omega)
      set d := χ - 4 with hd
      have hχd : χ = d + 4 := by omega
      have hsub3 : χ - 3 = d + 1 := by omega
      have hsub1 : χ - 1 = d + 3 := by omega
      rw [hsub3, hsub1, hχd] at hcancel
      rw [hχd] at hχn
      nlinarith
    · have hχeq : χ = 3 := by omega
      subst hχeq
      have h6n : 6 * n ≤ L * n := by nlinarith
      have hbound : L * (3 * n + 1) ≤ L * (n + 8) := by nlinarith
      have hcancel : 3 * n + 1 ≤ n + 8 := Nat.le_of_mul_le_mul_left hbound (by omega)
      omega
  · have hχeq : χ = 2 := by omega
    subst hχeq
    have h6n : 6 * n ≤ L * n := by nlinarith
    have hbound : L * (3 * n + 1) ≤ L * (n + 4) := by nlinarith
    have hcancel : 3 * n + 1 ≤ n + 4 := Nat.le_of_mul_le_mul_left hbound (by omega)
    omega

/-- The induced subgraph on non-isolated vertices has no isolated vertices and the same edge count. -/
@[category API, AMS 5]
private theorem active_induce_props {W : Type*} [Fintype W]
    (H : SimpleGraph W) [DecidableRel H.Adj] :
    let Hact := H.induce {w : W | 0 < H.degree w}
    (∀ v, 0 < Hact.degree v) ∧ Hact.edgeSet.ncard = H.edgeSet.ncard := by
  classical
  intro Hact
  constructor
  · intro v
    have hv : 0 < H.degree v.1 := v.2
    rw [SimpleGraph.degree, Finset.card_pos] at hv ⊢
    obtain ⟨w, hw⟩ := hv
    rw [SimpleGraph.mem_neighborFinset] at hw
    have hwpos : 0 < H.degree w := by
      rw [SimpleGraph.degree, Finset.card_pos]
      exact ⟨v.1, (SimpleGraph.mem_neighborFinset H w v.1).mpr ((H.adj_comm _ _).mp hw)⟩
    refine ⟨⟨w, hwpos⟩, (SimpleGraph.mem_neighborFinset Hact v ⟨w, hwpos⟩).mpr hw⟩
  · rw [← SimpleGraph.coe_edgeFinset, ← SimpleGraph.coe_edgeFinset,
        Set.ncard_coe_finset, Set.ncard_coe_finset]
    let f : Hact.edgeFinset → H.edgeFinset := fun e =>
      ⟨Sym2.map Subtype.val e.1, by
        rcases e with ⟨e, he⟩
        induction e using Sym2.ind with
        | _ u v =>
          rw [SimpleGraph.mem_edgeFinset] at he ⊢
          exact he⟩
    have hf_bij : Function.Bijective f := by
      constructor
      · intro e₁ e₂ heq
        apply Subtype.ext
        have hval : Sym2.map Subtype.val e₁.1 = Sym2.map Subtype.val e₂.1 := congrArg Subtype.val heq
        exact Sym2.map.injective Subtype.val_injective hval
      · intro e
        rcases e with ⟨e, he⟩
        induction e using Sym2.ind with
        | _ u v =>
          have huv : H.Adj u v := SimpleGraph.mem_edgeFinset.mp he
          have hu : 0 < H.degree u := by
            rw [SimpleGraph.degree, Finset.card_pos]
            exact ⟨v, (SimpleGraph.mem_neighborFinset H u v).mpr huv⟩
          have hv : 0 < H.degree v := by
            rw [SimpleGraph.degree, Finset.card_pos]
            exact ⟨u, (SimpleGraph.mem_neighborFinset H v u).mpr ((H.adj_comm _ _).mp huv)⟩
          refine ⟨⟨s(⟨u, hu⟩, ⟨v, hv⟩), SimpleGraph.mem_edgeFinset.mpr huv⟩, ?_⟩
          apply Subtype.ext
          rfl
    have hcard_eq := Fintype.card_of_bijective hf_bij
    rwa [Fintype.card_coe, Fintype.card_coe] at hcard_eq

/-- Any graph with `0` edges is contained in any graph on at least as many vertices. -/
@[category API, AMS 5]
private theorem isContained_of_zero_edges {V W : Type*} [Fintype V] [Fintype W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (G : SimpleGraph V)
    (hm0 : H.edgeSet.ncard = 0) (hcard : Fintype.card W ≤ Fintype.card V) :
    H.IsContained G := by
  classical
  have hno_adj : ∀ u v : W, ¬ H.Adj u v := by
    intro u v huv
    have hmem : s(u, v) ∈ H.edgeFinset := SimpleGraph.mem_edgeFinset.mpr huv
    have hpos : 0 < H.edgeFinset.card := Finset.card_pos.mpr ⟨_, hmem⟩
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset] at hm0
    omega
  obtain ⟨S, _, hScard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset V))
    (n := Fintype.card W) (by simpa using hcard)
  let e : W ≃ S := Fintype.equivOfCardEq (by rw [Fintype.card_coe, hScard])
  exact ⟨{
    toHom := {
      toFun := fun w => (e w).1
      map_rel' := fun {u v} huv => absurd huv (hno_adj u v) }
    injective' := fun u v huv => e.injective (Subtype.ext huv) }⟩

/-- Combining a Blue clique `U₁` of size `|W \ S|` with a Blue copy of `H[S]` inside `U₂`,
    when all edges between `U₁` and `U₂` are Blue. -/
@[category API, AMS 5]
private theorem isContained_of_clique_union_induce {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W]
    (H : SimpleGraph W) (C : SimpleGraph V)
    (S : Finset W) (U₁ U₂ : Finset V)
    (hdisj : Disjoint U₁ U₂)
    (hU₁_card : U₁.card = (Finset.univ \ S).card)
    (hU₁_clique : ∀ u ∈ U₁, ∀ v ∈ U₁, u ≠ v → Cᶜ.Adj u v)
    (hcross : ∀ u ∈ U₁, ∀ v ∈ U₂, Cᶜ.Adj u v)
    (hU₂_copy : (H.induce (S : Set W)).IsContained (C.induce (U₂ : Set V))ᶜ) :
    H.IsContained Cᶜ := by
  classical
  obtain ⟨f⟩ := hU₂_copy
  let e : ↥(Finset.univ \ S) ≃ ↥U₁ :=
    Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hU₁_card])
  let φ : W → V := fun w =>
    if hw : w ∈ S then (f ⟨w, hw⟩).1
    else (e ⟨w, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hw⟩⟩).1
  have hφ_inj : Function.Injective φ := by
    intro u v huv
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
    · simp only [φ, hu, hv, ↓reduceDIte] at huv
      have := f.injective (Subtype.ext huv)
      exact congrArg Subtype.val this
    · exfalso
      simp only [φ, hu, hv, ↓reduceDIte] at huv
      have h1 : (f ⟨u, hu⟩).1 ∈ U₂ := (f ⟨u, hu⟩).2
      have h2 : (e ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩⟩).1 ∈ U₁ := (e _).2
      rw [huv] at h1
      exact Finset.disjoint_left.mp hdisj h2 h1
    · exfalso
      simp only [φ, hu, hv, ↓reduceDIte] at huv
      have h1 : (f ⟨v, hv⟩).1 ∈ U₂ := (f ⟨v, hv⟩).2
      have h2 : (e ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu⟩⟩).1 ∈ U₁ := (e _).2
      rw [← huv] at h1
      exact Finset.disjoint_left.mp hdisj h2 h1
    · simp only [φ, hu, hv, ↓reduceDIte] at huv
      have := e.injective (Subtype.ext huv)
      exact congrArg Subtype.val this
  refine ⟨{
    toHom := {
      toFun := φ
      map_rel' := by
        intro u v huv
        by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
        · simp only [φ, hu, hv, ↓reduceDIte]
          have h := f.toHom.map_rel' (a := ⟨u, hu⟩) (b := ⟨v, hv⟩) huv
          rw [SimpleGraph.compl_adj] at h ⊢
          exact ⟨fun heq => h.1 (Subtype.ext heq), h.2⟩
        · simp only [φ, hu, hv, ↓reduceDIte]
          exact (Cᶜ.adj_comm _ _).mp
            (hcross _ (e ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩⟩).2 _ (f ⟨u, hu⟩).2)
        · simp only [φ, hu, hv, ↓reduceDIte]
          exact hcross _ (e ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu⟩⟩).2 _ (f ⟨v, hv⟩).2
        · simp only [φ, hu, hv, ↓reduceDIte]
          have hne : (e ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu⟩⟩).1 ≠
                     (e ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩⟩).1 := by
            intro heq
            have := e.injective (Subtype.ext heq)
            exact H.ne_of_adj huv (congrArg Subtype.val this)
          exact hU₁_clique _ (e _).2 _ (e _).2 hne }
    injective' := hφ_inj }⟩

end


/- === Module4_MainInduction.lean === -/

section

open SimpleGraph

/-- Lifting a copy from an induced subgraph to the ambient graph. -/
@[category API, AMS 5]
private theorem isContained_of_induce {α V : Type*} {G : SimpleGraph α} {C : SimpleGraph V} {S : Set V}
    (h : G.IsContained (C.induce S)) : G.IsContained C := by
  obtain ⟨f⟩ := h
  exact ⟨{
    toHom := {
      toFun := fun a => (f a).1
      map_rel' := fun hab => f.toHom.map_rel' hab }
    injective' := fun a b hab => f.injective (Subtype.ext hab) }⟩

/-- Lifting a copy from `(C.induce S)ᶜ` to `Cᶜ`. -/
@[category API, AMS 5]
private theorem isContained_compl_of_induce {α V : Type*} {G : SimpleGraph α} {C : SimpleGraph V}
    {S : Set V} (h : G.IsContained (C.induce S)ᶜ) : G.IsContained Cᶜ := by
  obtain ⟨f⟩ := h
  exact ⟨{
    toHom := {
      toFun := fun a => (f a).1
      map_rel' := fun hab => by
        have h' := f.toHom.map_rel' hab
        rw [SimpleGraph.compl_adj] at h' ⊢
        exact ⟨fun heq => h'.1 (Subtype.ext heq), h'.2⟩ }
    injective' := fun a b hab => f.injective (Subtype.ext hab) }⟩

/-- In a graph without isolated vertices, `|W| ≤ 2 * e(H)`. -/
@[category API, AMS 5]
private theorem card_le_two_mul_edgeSet_ncard {W : Type*} [Fintype W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hnoiso : ∀ v, 0 < H.degree v) :
    Fintype.card W ≤ 2 * H.edgeSet.ncard := by
  rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  have hsum := H.sum_degrees_eq_twice_card_edges
  have hle : Fintype.card W ≤ ∑ v : W, H.degree v := by
    calc Fintype.card W = ∑ _v : W, 1 := by simp
      _ ≤ ∑ v : W, H.degree v := Finset.sum_le_sum (fun v _ => hnoiso v)
  omega

/-- Deleting a vertex `u` reduces the edge count by exactly `H.degree u`. -/
@[category API, AMS 5]
private theorem edgeSet_ncard_induce_ne {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (u : W) :
    (H.induce {w : W | w ≠ u}).edgeSet.ncard + H.degree u = H.edgeSet.ncard := by
  classical
  set H' := H.induce {w : W | w ≠ u}
  rw [← SimpleGraph.coe_edgeFinset, ← SimpleGraph.coe_edgeFinset,
      Set.ncard_coe_finset, Set.ncard_coe_finset]
  let inc : Finset (Sym2 W) := H.edgeFinset.filter (fun e => u ∈ e)
  let noninc : Finset (Sym2 W) := H.edgeFinset.filter (fun e => u ∉ e)
  have hsplit : noninc.card + inc.card = H.edgeFinset.card := by
    simpa [inc, noninc, add_comm] using
      Finset.card_filter_add_card_filter_not (s := H.edgeFinset) (p := fun e => u ∈ e)
  have hinc : inc.card = H.degree u := by
    let φ : H.neighborFinset u → inc := fun w =>
      ⟨s(u, w.1), Finset.mem_filter.mpr
        ⟨SimpleGraph.mem_edgeFinset.mpr ((SimpleGraph.mem_neighborFinset H u w.1).mp w.2),
         Sym2.mem_mk_left u w.1⟩⟩
    have hbij : Function.Bijective φ := by
      constructor
      · intro a b hab
        have hsym : s(u, a.1) = s(u, b.1) := congrArg Subtype.val hab
        rw [Sym2.eq_iff] at hsym
        rcases hsym with ⟨_, h⟩ | ⟨h1, _⟩
        · exact Subtype.ext h
        · exfalso
          exact H.ne_of_adj ((SimpleGraph.mem_neighborFinset H u b.1).mp b.2) h1
      · intro e
        rcases e with ⟨e, he⟩
        induction e using Sym2.ind with
        | _ x y =>
          have hmem := Finset.mem_filter.mp he
          have hadj : H.Adj x y := SimpleGraph.mem_edgeFinset.mp hmem.1
          rcases Sym2.mem_iff.mp hmem.2 with rfl | rfl
          · refine ⟨⟨y, (SimpleGraph.mem_neighborFinset H u y).mpr hadj⟩, ?_⟩
            apply Subtype.ext; rfl
          · refine ⟨⟨x, (SimpleGraph.mem_neighborFinset H u x).mpr ((H.adj_comm _ _).mp hadj)⟩, ?_⟩
            apply Subtype.ext; exact Sym2.eq_swap
    have hc := Fintype.card_of_bijective hbij
    rw [Fintype.card_coe, Fintype.card_coe] at hc
    rw [← hc, SimpleGraph.degree]
  have hnoninc : H'.edgeFinset.card = noninc.card := by
    let ψ : H'.edgeFinset → noninc := fun e =>
      ⟨Sym2.map Subtype.val e.1, by
        rcases e with ⟨e, he⟩
        induction e using Sym2.ind with
        | _ a b =>
          rw [SimpleGraph.mem_edgeFinset] at he
          refine Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr he, ?_⟩
          simp only [Sym2.map_mk, Sym2.mem_iff, not_or]
          exact ⟨a.2.symm, b.2.symm⟩⟩
    have hbij : Function.Bijective ψ := by
      constructor
      · intro a b hab
        apply Subtype.ext
        exact Sym2.map.injective Subtype.val_injective (congrArg Subtype.val hab)
      · intro e
        rcases e with ⟨e, he⟩
        induction e using Sym2.ind with
        | _ x y =>
          have hmem := Finset.mem_filter.mp he
          have hadj : H.Adj x y := SimpleGraph.mem_edgeFinset.mp hmem.1
          have hnot : u ≠ x ∧ u ≠ y := by
            simpa [Sym2.mem_iff, not_or] using hmem.2
          refine ⟨⟨s(⟨x, hnot.1.symm⟩, ⟨y, hnot.2.symm⟩), SimpleGraph.mem_edgeFinset.mpr hadj⟩, ?_⟩
          apply Subtype.ext; rfl
    have hc := Fintype.card_of_bijective hbij
    rwa [Fintype.card_coe, Fintype.card_coe] at hc
  omega

/-- Splitting edges across a vertex partition with no crossing edges. -/
@[category API, AMS 5]
private theorem edgeSet_ncard_partition_no_cross {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (S₁ : Finset W)
    (hclosed : ∀ x y : W, H.Adj x y → (x ∈ S₁ ↔ y ∈ S₁)) :
    (H.induce (S₁ : Set W)).edgeSet.ncard +
    (H.induce ((Finset.univ \ S₁ : Finset W) : Set W)).edgeSet.ncard =
    H.edgeSet.ncard := by
  classical
  set S₂ : Finset W := Finset.univ \ S₁
  set H₁ := H.induce (S₁ : Set W)
  set H₂ := H.induce (S₂ : Set W)
  rw [← SimpleGraph.coe_edgeFinset, ← SimpleGraph.coe_edgeFinset, ← SimpleGraph.coe_edgeFinset,
      Set.ncard_coe_finset, Set.ncard_coe_finset, Set.ncard_coe_finset]
  let E₁ : Finset (Sym2 W) := H.edgeFinset.filter (fun e => ∀ v ∈ e, v ∈ S₁)
  let E₂ : Finset (Sym2 W) := H.edgeFinset.filter (fun e => ¬ ∀ v ∈ e, v ∈ S₁)
  have hsplit : E₁.card + E₂.card = H.edgeFinset.card :=
    Finset.card_filter_add_card_filter_not (s := H.edgeFinset) (p := fun e => ∀ v ∈ e, v ∈ S₁)
  have hcard1 : H₁.edgeFinset.card = E₁.card := by
    let φ : H₁.edgeFinset → E₁ := fun e =>
      ⟨Sym2.map Subtype.val e.1, by
        rcases e with ⟨e, he⟩
        induction e using Sym2.ind with
        | _ a b =>
          rw [SimpleGraph.mem_edgeFinset] at he
          refine Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr he, ?_⟩
          intro v hv
          simp only [Sym2.map_mk, Sym2.mem_iff] at hv
          rcases hv with rfl | rfl
          · exact a.2
          · exact b.2⟩
    have hbij : Function.Bijective φ := by
      constructor
      · intro a b hab
        apply Subtype.ext
        exact Sym2.map.injective Subtype.val_injective (congrArg Subtype.val hab)
      · intro e
        rcases e with ⟨e, he⟩
        induction e using Sym2.ind with
        | _ x y =>
          have hmem := Finset.mem_filter.mp he
          have hadj : H.Adj x y := SimpleGraph.mem_edgeFinset.mp hmem.1
          have hx : x ∈ S₁ := hmem.2 x (Sym2.mem_mk_left x y)
          have hy : y ∈ S₁ := hmem.2 y (Sym2.mem_mk_right x y)
          refine ⟨⟨s(⟨x, hx⟩, ⟨y, hy⟩), SimpleGraph.mem_edgeFinset.mpr hadj⟩, ?_⟩
          apply Subtype.ext; rfl
    have hc := Fintype.card_of_bijective hbij
    rwa [Fintype.card_coe, Fintype.card_coe] at hc
  have hcard2 : H₂.edgeFinset.card = E₂.card := by
    let φ : H₂.edgeFinset → E₂ := fun e =>
      ⟨Sym2.map Subtype.val e.1, by
        rcases e with ⟨e, he⟩
        induction e using Sym2.ind with
        | _ a b =>
          rw [SimpleGraph.mem_edgeFinset] at he
          refine Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr he, ?_⟩
          intro hall
          have ha2 := (Finset.mem_sdiff.mp a.2).2
          exact ha2 (hall a.1 (by simp))⟩
    have hbij : Function.Bijective φ := by
      constructor
      · intro a b hab
        apply Subtype.ext
        exact Sym2.map.injective Subtype.val_injective (congrArg Subtype.val hab)
      · intro e
        rcases e with ⟨e, he⟩
        induction e using Sym2.ind with
        | _ x y =>
          have hmem := Finset.mem_filter.mp he
          have hadj : H.Adj x y := SimpleGraph.mem_edgeFinset.mp hmem.1
          have hxnot : x ∉ S₁ := by
            intro hx
            have hy : y ∈ S₁ := (hclosed x y hadj).mp hx
            apply hmem.2
            intro v hv
            rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption
          have hynot : y ∉ S₁ := fun hy => hxnot ((hclosed x y hadj).mpr hy)
          have hx2 : x ∈ S₂ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxnot⟩
          have hy2 : y ∈ S₂ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hynot⟩
          refine ⟨⟨s(⟨x, hx2⟩, ⟨y, hy2⟩), SimpleGraph.mem_edgeFinset.mpr hadj⟩, ?_⟩
          apply Subtype.ext; rfl
    have hc := Fintype.card_of_bijective hbij
    rwa [Fintype.card_coe, Fintype.card_coe] at hc
  omega

/-- If `C` has no `cycleGraph ℓ` (`ℓ ≥ 3`), the Red neighborhood of any `v` has no `pathGraph (ℓ - 1)`. -/
@[category API, AMS 5]
private theorem no_pathGraph_pred_in_nbhd {V : Type*} (C : SimpleGraph V) {ℓ : ℕ} (hℓ : 3 ≤ ℓ)
    (hcycle : ∀ (f : Fin ℓ → V), Function.Injective f →
      (∀ i : Fin ℓ, C.Adj (f i) (f ⟨(i.1 + 1) % ℓ, Nat.mod_lt _ (by omega)⟩)) →
      (SimpleGraph.cycleGraph ℓ).IsContained C)
    (hnoC : ¬ (SimpleGraph.cycleGraph ℓ).IsContained C)
    (v : V) (S : Set V) (hS : ∀ x ∈ S, C.Adj v x) :
    ¬ (SimpleGraph.pathGraph (ℓ - 1)).IsContained (C.induce S) := by
  intro ⟨p⟩
  apply hnoC
  let f : Fin ℓ → V := fun i =>
    if hi : i.1 = 0 then v
    else (p ⟨i.1 - 1, by omega⟩).1
  have hfinj : Function.Injective f := by
    intro a b hab
    by_cases ha : a.1 = 0 <;> by_cases hb : b.1 = 0
    · exact Fin.ext (by omega)
    · exfalso
      simp only [f, ha, hb, ↓reduceDIte] at hab
      have hadj := hS _ (p ⟨b.1 - 1, by omega⟩).2
      rw [← hab] at hadj
      exact C.ne_of_adj hadj rfl
    · exfalso
      simp only [f, ha, hb, ↓reduceDIte] at hab
      have hadj := hS _ (p ⟨a.1 - 1, by omega⟩).2
      rw [hab] at hadj
      exact C.ne_of_adj hadj rfl
    · simp only [f, ha, hb, ↓reduceDIte] at hab
      have hpeq := p.injective (Subtype.ext hab)
      have hval : a.1 - 1 = b.1 - 1 := congrArg Fin.val hpeq
      exact Fin.ext (by omega)
  refine hcycle f hfinj ?_
  intro i
  by_cases hi0 : i.1 = 0
  · have hnext : (0 + 1) % ℓ ≠ 0 := by
      rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega : 1 < ℓ)]
      exact Nat.one_ne_zero
    simp only [f, hi0, ↓reduceDIte, hnext]
    exact hS _ (p _).2
  · by_cases hilast : i.1 + 1 = ℓ
    · have hnext : (i.1 + 1) % ℓ = 0 := by rw [hilast, Nat.mod_self]
      simp only [f, hi0, ↓reduceDIte, hnext]
      exact (C.adj_comm _ _).mp (hS _ (p ⟨i.1 - 1, by omega⟩).2)
    · have hlt : i.1 + 1 < ℓ := by omega
      have hnext : (i.1 + 1) % ℓ = i.1 + 1 := Nat.mod_eq_of_lt hlt
      have hnext0 : (i.1 + 1) % ℓ ≠ 0 := by omega
      simp only [f, hi0, ↓reduceDIte, hnext0]
      have hadjP : (SimpleGraph.pathGraph (ℓ - 1)).Adj ⟨i.1 - 1, by omega⟩ ⟨(i.1 + 1) % ℓ - 1, by omega⟩ := by
        rw [SimpleGraph.pathGraph_adj]
        left
        dsimp only
        omega
      exact p.toHom.map_rel' hadjP

end


/- === Module4_MainProof.lean === -/

section

open SimpleGraph

/-- Bundle of the Module 1 & 2 theorems (exact signatures) to type-check the main induction standalone. -/
private structure ExternalLemmas.{u, v} (chiFn : ∀ {W : Type v} [Fintype W], SimpleGraph W → ℕ) where
  isColorable : ∀ {W : Type v}, SimpleGraph W → ℕ → Prop
  chi_colorable : ∀ {W : Type v} [Fintype W] (H : SimpleGraph W), isColorable H (chiFn H)
  chi_le_card : ∀ {W : Type v} [Fintype W] (H : SimpleGraph W), chiFn H ≤ Fintype.card W
  two_le_chi_of_edge : ∀ {W : Type v} [Fintype W] (H : SimpleGraph W),
    1 ≤ H.edgeSet.ncard → 2 ≤ chiFn H
  cycleGraph_of_cycle : ∀ {V : Type u} {G : SimpleGraph V} {ℓ : ℕ} (_hℓ : 3 ≤ ℓ),
    ∀ (f : Fin ℓ → V), Function.Injective f →
    (∀ i : Fin ℓ, G.Adj (f i) (f ⟨(i.1 + 1) % ℓ, Nat.mod_lt _ (by omega)⟩)) →
    (SimpleGraph.cycleGraph ℓ).IsContained G
  ramsey_path_of_colorable : ∀ {V : Type u} {W : Type v} [Fintype V] [Fintype W]
    (C : SimpleGraph V) (H : SimpleGraph W) {s t : ℕ}, 2 ≤ s → 1 ≤ t → isColorable H t →
    Fintype.card W + (s - 2) * (t - 1) ≤ Fintype.card V →
    (SimpleGraph.pathGraph s).IsContained C ∨ H.IsContained Cᶜ
  ramsey_path_general : ∀ {V : Type u} {W : Type v} [Fintype V] [Fintype W]
    (C : SimpleGraph V) (H : SimpleGraph W) {s : ℕ}, 2 ≤ s → 1 ≤ Fintype.card W →
    (s - 1) * (Fintype.card W - 1) + 1 ≤ Fintype.card V →
    (SimpleGraph.pathGraph s).IsContained C ∨ H.IsContained Cᶜ
  ramsey_path_clique : ∀ {V : Type u} [Fintype V] [DecidableEq V]
    (C : SimpleGraph V) {s r : ℕ}, 2 ≤ s → 1 ≤ r →
    (s - 1) * (r - 1) + 1 ≤ Fintype.card V →
    (SimpleGraph.pathGraph s).IsContained C ∨
    ∃ U : Finset V, U.card = r ∧ ∀ x ∈ U, ∀ y ∈ U, x ≠ y → Cᶜ.Adj x y
  edge_lower_bound_chi : ∀ {W : Type v} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
    (∀ x, 2 ≤ H.degree x) →
    2 * Fintype.card W ≤ 2 * H.edgeSet.ncard ∧
    (3 ≤ chiFn H → 2 * Fintype.card W + chiFn H * (chiFn H - 3) ≤ 2 * H.edgeSet.ncard)
  card_le_edges_add_one : ∀ {W : Type v} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
    H.Connected → Fintype.card W ≤ H.edgeSet.ncard + 1
  ramsey_cycle_C3 : ∀ {V : Type u} [Fintype V] (C : SimpleGraph V) {ℓ : ℕ}, 3 ≤ ℓ →
    3 * ℓ - 2 ≤ Fintype.card V →
    (SimpleGraph.cycleGraph ℓ).IsContained C ∨ (SimpleGraph.cycleGraph 3).IsContained Cᶜ
  second_nbhd_no_P4 : ∀ {V : Type u} (C : SimpleGraph V),
    ¬ (SimpleGraph.cycleGraph 5).IsContained C →
    ∀ (v : V) (U₁ Γ : Set V), (∀ x ∈ U₁, C.Adj v x) → v ∉ Γ → Disjoint U₁ Γ →
    (∀ x ∈ Γ, ∃ x' ∈ U₁, C.Adj x x') →
    ¬ (SimpleGraph.pathGraph 4).IsContained (C.induce Γ)
  second_nbhd_no_P_succ : ∀ {V : Type u} (C : SimpleGraph V) {ℓ : ℕ}, 7 ≤ ℓ →
    ¬ (SimpleGraph.cycleGraph ℓ).IsContained C →
    ∀ (v : V) (U₁ Γ : Set V), (∀ x ∈ U₁, C.Adj v x) → v ∉ Γ → Disjoint U₁ Γ →
    (∀ x ∈ Γ, ∃ x' ∈ U₁, C.Adj x x') →
    ¬ (SimpleGraph.pathGraph (ℓ + 1)).IsContained (C.induce Γ)
  exists_bipartition : ∀ {W : Type v} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj],
    3 ≤ Fintype.card W → 1 ≤ H.edgeSet.ncard →
    ∃ S : Finset W, S.card = (Fintype.card W + 1) / 2 - 1 ∧
      4 * (H.induce (S : Set W)).edgeSet.ncard < H.edgeSet.ncard

@[category API, AMS 5]
private lemma isContained_of_induce' {α V : Type*} {G : SimpleGraph α} {C : SimpleGraph V}
    {S : Set V} (h : G.IsContained (C.induce S)) : G.IsContained C := by
  obtain ⟨f⟩ := h
  exact ⟨{
    toHom := { toFun := fun a => (f a).1, map_rel' := fun hab => f.toHom.map_rel' hab }
    injective' := fun a b hab => f.injective (Subtype.ext hab) }⟩

@[category API, AMS 5]
private lemma isContained_compl_of_induce' {α V : Type*} {G : SimpleGraph α} {C : SimpleGraph V}
    {S : Set V} (h : G.IsContained (C.induce S)ᶜ) : G.IsContained Cᶜ := by
  obtain ⟨f⟩ := h
  exact ⟨{
    toHom := {
      toFun := fun a => (f a).1
      map_rel' := fun hab => by
        have h' := f.toHom.map_rel' hab
        rw [SimpleGraph.compl_adj] at h' ⊢
        exact ⟨fun heq => h'.1 (Subtype.ext heq), h'.2⟩ }
    injective' := fun a b hab => f.injective (Subtype.ext hab) }⟩

@[category API, AMS 5]
private lemma card_le_two_mul_edges' {W : Type*} [Fintype W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (hnoiso : ∀ v, 0 < H.degree v) :
    Fintype.card W ≤ 2 * H.edgeSet.ncard := by
  rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  have hsum := H.sum_degrees_eq_twice_card_edges
  have hle : Fintype.card W ≤ ∑ v : W, H.degree v := by
    calc Fintype.card W = ∑ _v : W, 1 := by simp
      _ ≤ ∑ v : W, H.degree v := Finset.sum_le_sum (fun v _ => hnoiso v)
  omega

@[category API, AMS 5]
private lemma walk_mem_of_closed {W : Type*} {H : SimpleGraph W} {T : Set W}
    (hclosed : ∀ x y, H.Adj x y → (x ∈ T ↔ y ∈ T)) {a b : W} (p : H.Walk a b) (ha : a ∈ T) :
    b ∈ T := by
  induction p with
  | nil => exact ha
  | cons hadj _ ih => exact ih ((hclosed _ _ hadj).mp ha)

/-- Pigeonhole via `card_biUnion_le`: if every `z ∈ R` has a Red neighbor in nonempty `Y`,
    some `v ∈ Y` has `Y.card * |R.filter (C.Adj v)| ≥ R.card`. -/
@[category API, AMS 5]
private lemma exists_high_red_degree {V : Type*} [DecidableEq V]
    (C : SimpleGraph V) [DecidableRel C.Adj] (Y R : Finset V) (hY : Y.Nonempty)
    (hcov : ∀ z ∈ R, ∃ y ∈ Y, C.Adj y z) :
    ∃ v ∈ Y, R.card ≤ Y.card * (R.filter (fun z => C.Adj v z)).card := by
  by_contra hall
  push Not at hall
  have hsub : R ⊆ Y.biUnion (fun y => R.filter (fun z => C.Adj y z)) := by
    intro z hz
    obtain ⟨y, hyY, hadj⟩ := hcov z hz
    exact Finset.mem_biUnion.mpr ⟨y, hyY, Finset.mem_filter.mpr ⟨hz, hadj⟩⟩
  have h1 : R.card ≤ ∑ y ∈ Y, (R.filter (fun z => C.Adj y z)).card :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have h2 : ∑ y ∈ Y, Y.card * (R.filter (fun z => C.Adj y z)).card < ∑ _y ∈ Y, R.card :=
    Finset.sum_lt_sum_of_nonempty hY (fun y hy => hall y hy)
  rw [← Finset.mul_sum, Finset.sum_const, smul_eq_mul] at h2
  have h3 : Y.card * R.card ≤ Y.card * ∑ y ∈ Y, (R.filter (fun z => C.Adj y z)).card :=
    Nat.mul_le_mul_left Y.card h1
  omega

/-- Combined induction step for `ℓ = 5` and `ℓ ≥ 7`: `R(C_ℓ, H) ≤ (ℓ - 1) * m + 1`. -/
@[category API, AMS 5]
private theorem ramsey_odd_cycle_ge_five.{u, v}
    {chiFn : ∀ {W : Type v} [Fintype W], SimpleGraph W → ℕ}
    (E : ExternalLemmas.{u, v} chiFn)
    -- Helpers already proved cleanly in Modules 3 & 4:
    (hedge_del : ∀ {W : Type v} [Fintype W] [DecidableEq W]
      (H : SimpleGraph W) [DecidableRel H.Adj] (u : W),
      (H.induce {w : W | w ≠ u}).edgeSet.ncard + H.degree u = H.edgeSet.ncard)
    (hedge_part : ∀ {W : Type v} [Fintype W] [DecidableEq W]
      (H : SimpleGraph W) [DecidableRel H.Adj] (S₁ : Finset W),
      (∀ x y : W, H.Adj x y → (x ∈ S₁ ↔ y ∈ S₁)) →
      (H.induce (S₁ : Set W)).edgeSet.ncard +
      (H.induce ((Finset.univ \ S₁ : Finset W) : Set W)).edgeSet.ncard = H.edgeSet.ncard)
    (hno_path_nbhd : ∀ {V : Type u} (C : SimpleGraph V) {ℓ : ℕ}, 3 ≤ ℓ →
      ¬ (SimpleGraph.cycleGraph ℓ).IsContained C →
      ∀ (v : V) (S : Set V), (∀ x ∈ S, C.Adj v x) →
      ¬ (SimpleGraph.pathGraph (ℓ - 1)).IsContained (C.induce S))
    (hcard3 : ∀ {W : Type v} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
      Fintype.card W = 3 → (∀ w, 2 ≤ H.degree w) →
      H.edgeSet.ncard = 3 ∧ Nonempty (H ≃g SimpleGraph.cycleGraph 3))
    (hact_props : ∀ {W : Type v} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
      (∀ w, 0 < (H.induce {x : W | 0 < H.degree x}).degree w) ∧
      (H.induce {x : W | 0 < H.degree x}).edgeSet.ncard = H.edgeSet.ncard)
    (hact_ext : ∀ {V : Type u} {W : Type v} [Fintype V] [Fintype W]
      (H : SimpleGraph W) [DecidableRel H.Adj] (G : SimpleGraph V),
      Fintype.card W ≤ Fintype.card V →
      (H.induce {x : W | 0 < H.degree x}).IsContained G → H.IsContained G)
    (hzero_edges : ∀ {V : Type u} {W : Type v} [Fintype V] [Fintype W]
      (H : SimpleGraph W) [DecidableRel H.Adj] (G : SimpleGraph V),
      H.edgeSet.ncard = 0 → Fintype.card W ≤ Fintype.card V → H.IsContained G)
    (hclique_union : ∀ {V : Type u} {W : Type v} [Fintype V] [Fintype W]
      [DecidableEq V] [DecidableEq W] (H : SimpleGraph W) (C : SimpleGraph V)
      (S : Finset W) (U₁ U₂ : Finset V), Disjoint U₁ U₂ →
      U₁.card = (Finset.univ \ S).card →
      (∀ x ∈ U₁, ∀ y ∈ U₁, x ≠ y → Cᶜ.Adj x y) →
      (∀ x ∈ U₁, ∀ y ∈ U₂, Cᶜ.Adj x y) →
      (H.induce (S : Set W)).IsContained (C.induce (U₂ : Set V))ᶜ → H.IsContained Cᶜ)
    (harith5 : ∀ {n m χ u₂ g : ℕ}, 3 ≤ n → 2 ≤ χ → 2 * n ≤ 2 * m →
      (3 ≤ χ → 2 * n + χ * (χ - 3) ≤ 2 * m) → u₂ + 1 ≤ m → g + 1 ≤ n + 2 * (χ - 1) →
      4 * m + 1 ≤ 1 + (n / 2 + 1) + g + u₂ → False)
    (harith7 : ∀ {ℓ n m χ u₂ g : ℕ}, 7 ≤ ℓ → 4 ≤ n → 2 ≤ χ → χ ≤ n → 2 * n ≤ 2 * m →
      (3 ≤ χ → 2 * n + χ * (χ - 3) ≤ 2 * m) → 4 * u₂ + (ℓ - 1) ≤ (ℓ - 1) * m →
      g + 1 ≤ n + (ℓ - 1) * (χ - 1) → (ℓ - 1) * m + 1 ≤ 1 + (n / 2 + 1) + g + u₂ → False)
    {ℓ : ℕ} (hℓ : 5 ≤ ℓ) (hℓ_odd : ℓ = 5 ∨ 7 ≤ ℓ) :
    ∀ (m : ℕ), 1 ≤ m →
      ∀ (V : Type u) (W : Type v) [Fintype V] [Fintype W]
        (C : SimpleGraph V) (H : SimpleGraph W) [DecidableRel H.Adj],
        (∀ w, 0 < H.degree w) → H.edgeSet.ncard = m →
        (ℓ - 1) * m + 1 ≤ Fintype.card V →
        (SimpleGraph.cycleGraph ℓ).IsContained C ∨ H.IsContained Cᶜ := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm V W _ _ C H _ hnoiso hm_eq hcardV
    classical
    -- Base case m = 1
    by_cases hm1 : m = 1
    · subst hm1
      have hcardW_le : Fintype.card W ≤ 2 := by
        have := card_le_two_mul_edges' H hnoiso
        omega
      have hnonempty_e : H.edgeFinset.Nonempty := by
        rw [← Finset.card_pos, ← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]
        omega
      obtain ⟨e, he⟩ := hnonempty_e
      have hcardW_ge : 2 ≤ Fintype.card W := by
        induction e using Sym2.ind with
        | _ x y =>
          have hadj : H.Adj x y := SimpleGraph.mem_edgeFinset.mp he
          have hne : x ≠ y := H.ne_of_adj hadj
          have hsub : ({x, y} : Finset W).card ≤ Fintype.card W := Finset.card_le_univ _
          rw [Finset.card_pair hne] at hsub
          exact hsub
      have hcardW : Fintype.card W = 2 := by omega
      by_cases htop : C = ⊤
      · left
        subst htop
        have hVℓ : ℓ ≤ Fintype.card V := by omega
        obtain ⟨S, _, hScard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset V))
          (n := ℓ) (by simpa using hVℓ)
        let eqv : Fin ℓ ≃ S := Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe, hScard])
        refine E.cycleGraph_of_cycle (by omega) (fun i => (eqv i).1)
          (fun a b hab => eqv.injective (Subtype.ext hab)) (fun i => ?_)
        rw [SimpleGraph.top_adj]
        intro heq
        have hfin := eqv.injective (Subtype.ext heq)
        have hval := congrArg Fin.val hfin
        dsimp only at hval
        by_cases hlt : i.1 + 1 < ℓ
        · rw [Nat.mod_eq_of_lt hlt] at hval; omega
        · have : i.1 + 1 = ℓ := by omega
          rw [this, Nat.mod_self] at hval; omega
      · right
        have hne_pair : ∃ x y : V, x ≠ y ∧ ¬ C.Adj x y := by
          by_contra hall
          push Not at hall
          apply htop
          ext x y
          simp only [SimpleGraph.top_adj]
          exact ⟨C.ne_of_adj, hall x y⟩
        obtain ⟨x, y, hxy, hnot⟩ := hne_pair
        let eqv : W ≃ Fin 2 := Fintype.equivFinOfCardEq hcardW
        let f : W → V := fun w => if eqv w = 0 then x else y
        have hfinj : Function.Injective f := by
          intro a b hab
          by_cases ha : eqv a = 0 <;> by_cases hb : eqv b = 0
          · exact eqv.injective (ha.trans hb.symm)
          · simp only [f, ha, hb, ↓reduceIte] at hab; exact absurd hab hxy
          · simp only [f, ha, hb, ↓reduceIte] at hab; exact absurd hab.symm hxy
          · have ha1 : eqv a = 1 := by omega
            have hb1 : eqv b = 1 := by omega
            exact eqv.injective (ha1.trans hb1.symm)
        refine ⟨{
          toHom := {
            toFun := f
            map_rel' := by
              intro a b hab
              have hne : a ≠ b := H.ne_of_adj hab
              have hene : eqv a ≠ eqv b := fun h => hne (eqv.injective h)
              by_cases ha : eqv a = 0
              · have hb : eqv b ≠ 0 := by intro hb; exact hene (ha.trans hb.symm)
                simp only [f, ha, hb, ↓reduceIte]
                exact ⟨hxy, hnot⟩
              · have hb : eqv b = 0 := by omega
                simp only [f, ha, hb, ↓reduceIte]
                exact ⟨hxy.symm, fun h => hnot ((C.adj_comm _ _).mp h)⟩ }
          injective' := hfinj }⟩
    -- Inductive step: m ≥ 2
    have hm2 : 2 ≤ m := by omega
    have hnonempty_W : Nonempty W := by
      by_contra hempty
      rw [not_nonempty_iff] at hempty
      have h0 : Fintype.card W = 0 := Fintype.card_eq_zero
      have hcard_e : H.edgeFinset.card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro e _
        induction e using Sym2.ind with | _ x _ => exact hempty.elim x
      rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset] at hm_eq
      omega
    obtain ⟨w₀⟩ := hnonempty_W
    set S₁ : Finset W := Finset.univ.filter (fun w => H.Reachable w₀ w)
    set S₂ : Finset W := Finset.univ \ S₁
    have hclosed : ∀ x y : W, H.Adj x y → (x ∈ S₁ ↔ y ∈ S₁) := by
      intro x y hxy
      simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hx => hx.trans hxy.reachable, fun hy => hy.trans hxy.symm.reachable⟩
    -- Subcase A: H is disconnected (S₂ nonempty)
    by_cases hS₂ : S₂.Nonempty
    · set H₁ := H.induce (S₁ : Set W)
      set H₂ := H.induce (S₂ : Set W)
      have hnoiso1 : ∀ x : ↥(S₁ : Set W), 0 < H₁.degree x := by
        intro x
        have hx := hnoiso x.1
        rw [SimpleGraph.degree, Finset.card_pos] at hx ⊢
        obtain ⟨y, hy⟩ := hx
        rw [SimpleGraph.mem_neighborFinset] at hy
        have hyS₁ : y ∈ S₁ := (hclosed x.1 y hy).mp x.2
        exact ⟨⟨y, hyS₁⟩, (SimpleGraph.mem_neighborFinset H₁ x ⟨y, hyS₁⟩).mpr hy⟩
      have hnoiso2 : ∀ x : ↥(S₂ : Set W), 0 < H₂.degree x := by
        intro x
        have hx := hnoiso x.1
        rw [SimpleGraph.degree, Finset.card_pos] at hx ⊢
        obtain ⟨y, hy⟩ := hx
        rw [SimpleGraph.mem_neighborFinset] at hy
        have hyS₂ : y ∈ S₂ := by
          rw [Finset.mem_sdiff]
          exact ⟨Finset.mem_univ _, fun hy1 => (Finset.mem_sdiff.mp x.2).2 ((hclosed x.1 y hy).mpr hy1)⟩
        exact ⟨⟨y, hyS₂⟩, (SimpleGraph.mem_neighborFinset H₂ x ⟨y, hyS₂⟩).mpr hy⟩
      have hS₁_ne : S₁.Nonempty := ⟨w₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl w₀⟩⟩
      have hm1_pos : 1 ≤ H₁.edgeSet.ncard := by
        have h1 := card_le_two_mul_edges' H₁ hnoiso1
        have h2 : 0 < Fintype.card ↥(S₁ : Set W) := by
          simpa only [Finset.coe_sort_coe, Fintype.card_coe] using hS₁_ne.card_pos
        omega
      have hm2_pos : 1 ≤ H₂.edgeSet.ncard := by
        have h1 := card_le_two_mul_edges' H₂ hnoiso2
        have h2 : 0 < Fintype.card ↥(S₂ : Set W) := by
          simpa only [Finset.coe_sort_coe, Fintype.card_coe] using hS₂.card_pos
        omega
      have hmsum : H₁.edgeSet.ncard + H₂.edgeSet.ncard = m := by
        rw [← hm_eq]; exact hedge_part H S₁ hclosed
      set m₁ := H₁.edgeSet.ncard
      set m₂ := H₂.edgeSet.ncard
      have hih1 := ih m₁ (by omega) hm1_pos V ↥(S₁ : Set W) C H₁ hnoiso1 rfl
        (by nlinarith)
      rcases hih1 with hC | hf₁
      · exact Or.inl hC
      · obtain ⟨f₁⟩ := hf₁
        let img₁ : Finset V := Finset.univ.image (fun x : ↥(S₁ : Set W) => f₁ x)
        let V₂ : Finset V := Finset.univ \ img₁
        have himg₁_card : img₁.card = S₁.card := by
          dsimp only [img₁]
          rw [Finset.card_image_of_injective Finset.univ
            (show Function.Injective (fun x : ↥(S₁ : Set W) => f₁ x) from fun a b h => f₁.injective h),
            Finset.card_univ]
          exact Fintype.card_coe S₁
        have hS₁_le : S₁.card ≤ 2 * m₁ := by
          change S₁.card ≤ 2 * H₁.edgeSet.ncard
          have := card_le_two_mul_edges' H₁ hnoiso1
          simpa only [Finset.coe_sort_coe, Fintype.card_coe] using this
        have hV₂_card : (ℓ - 1) * m₂ + 1 ≤ Fintype.card ↥(V₂ : Set V) := by
          simp only [Finset.coe_sort_coe, Fintype.card_coe]
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
              Finset.card_univ, himg₁_card]
          have h2le : 2 * m₁ ≤ (ℓ - 1) * m₁ := Nat.mul_le_mul_right m₁ (by omega)
          have hmulsum : (ℓ - 1) * m₁ + (ℓ - 1) * m₂ = (ℓ - 1) * m := by
            rw [← mul_add, hmsum]
          omega
        have hih2 := ih m₂ (by omega) hm2_pos ↥(V₂ : Set V) ↥(S₂ : Set W)
          (C.induce (V₂ : Set V)) H₂ hnoiso2 rfl hV₂_card
        rcases hih2 with hC2 | hf₂
        · exact Or.inl (isContained_of_induce' hC2)
        · obtain ⟨f₂⟩ := hf₂
          right
          let φ : W → V := fun w =>
            if hw : w ∈ S₁ then f₁ ⟨w, hw⟩
            else (f₂ ⟨w, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hw⟩⟩).1
          have hφ_inj : Function.Injective φ := by
            intro a b hab
            by_cases ha : a ∈ S₁ <;> by_cases hb : b ∈ S₁
            · simp only [φ, ha, hb, ↓reduceDIte] at hab
              exact congrArg Subtype.val (f₁.injective hab)
            · exfalso
              simp only [φ, ha, hb, ↓reduceDIte] at hab
              have h1 : f₁ ⟨a, ha⟩ ∈ img₁ := Finset.mem_image.mpr ⟨⟨a, ha⟩, Finset.mem_univ _, rfl⟩
              have h2 : (f₂ ⟨b, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hb⟩⟩).1 ∈ V₂ := (f₂ _).2
              rw [hab] at h1
              exact (Finset.mem_sdiff.mp h2).2 h1
            · exfalso
              simp only [φ, ha, hb, ↓reduceDIte] at hab
              have h1 : f₁ ⟨b, hb⟩ ∈ img₁ := Finset.mem_image.mpr ⟨⟨b, hb⟩, Finset.mem_univ _, rfl⟩
              have h2 : (f₂ ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ha⟩⟩).1 ∈ V₂ := (f₂ _).2
              rw [← hab] at h1
              exact (Finset.mem_sdiff.mp h2).2 h1
            · simp only [φ, ha, hb, ↓reduceDIte] at hab
              exact congrArg Subtype.val (f₂.injective (Subtype.ext hab))
          refine ⟨{
            toHom := {
              toFun := φ
              map_rel' := by
                intro a b hab
                by_cases ha : a ∈ S₁
                · have hb : b ∈ S₁ := (hclosed a b hab).mp ha
                  simp only [φ, ha, hb, ↓reduceDIte]
                  exact f₁.toHom.map_rel' (a := ⟨a, ha⟩) (b := ⟨b, hb⟩) hab
                · have hb : b ∉ S₁ := fun hb => ha ((hclosed a b hab).mpr hb)
                  simp only [φ, ha, hb, ↓reduceDIte]
                  have h := f₂.toHom.map_rel'
                    (a := ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ha⟩⟩)
                    (b := ⟨b, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hb⟩⟩) hab
                  rw [SimpleGraph.compl_adj] at h ⊢
                  exact ⟨fun heq => h.1 (Subtype.ext heq), h.2⟩ }
            injective' := hφ_inj }⟩
    -- Subcase B: H is connected (S₂ = ∅)
    rw [Finset.not_nonempty_iff_eq_empty] at hS₂
    have : Nonempty W := ⟨w₀⟩
    have hconn : H.Connected := by
      refine ⟨fun a b => ?_⟩
      have ha : a ∈ S₁ := by
        by_contra hnot
        have : a ∈ S₂ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩
        rw [hS₂] at this; exact Finset.notMem_empty _ this
      have hb : b ∈ S₁ := by
        by_contra hnot
        have : b ∈ S₂ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩
        rw [hS₂] at this; exact Finset.notMem_empty _ this
      exact (Finset.mem_filter.mp ha).2.symm.trans (Finset.mem_filter.mp hb).2
    set n := Fintype.card W with hn_def
    have hn_le : n ≤ m + 1 := by
      have := E.card_le_edges_add_one H hconn
      omega
    have hn3 : 3 ≤ n := by
      by_contra hlt
      have hnle2 : n ≤ 2 := by omega
      have hdeg_le : ∀ w : W, H.degree w ≤ 1 := fun w => by
        have := H.degree_lt_card_verts w; omega
      have hsum := H.sum_degrees_eq_twice_card_edges
      have hle2 : ∑ w : W, H.degree w ≤ 2 := by
        calc ∑ w : W, H.degree w ≤ ∑ _w : W, 1 := Finset.sum_le_sum (fun w _ => hdeg_le w)
          _ = n := by simp [hn_def]
          _ ≤ 2 := hnle2
      rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset] at hm_eq
      omega
    -- Assume neither Red C_ℓ nor Blue H, and derive False
    by_contra hneither
    rw [not_or] at hneither
    obtain ⟨hnoC, hnoH⟩ := hneither
    -- Pick a minimum-degree vertex u of H
    obtain ⟨u, _, hu_min⟩ := Finset.exists_min_image (Finset.univ : Finset W) (fun w => H.degree w)
      (Finset.univ_nonempty_iff.mpr ⟨w₀⟩)
    set δ := H.degree u with hδ_def
    have hδ1 : 1 ≤ δ := hnoiso u
    have hmin_all : ∀ w : W, δ ≤ H.degree w := fun w => hu_min w (Finset.mem_univ w)
    -- Delete u: H' = H.induce {w | w ≠ u}
    set H' := H.induce {w : W | w ≠ u}
    have hnoiso' : ∀ w : {x : W // x ≠ u}, 0 < H'.degree w := by
      intro w
      by_contra h0
      have hdeg0 : H'.degree w = 0 := by omega
      have hw_nb : ∀ z : W, H.Adj w.1 z → z = u := by
        intro z hz
        by_contra hzu
        have hmem : ⟨z, hzu⟩ ∈ H'.neighborFinset w := (SimpleGraph.mem_neighborFinset H' w ⟨z, hzu⟩).mpr hz
        have hpos : 0 < H'.degree w := Finset.card_pos.mpr ⟨_, hmem⟩
        omega
      have hw_deg1 : H.degree w.1 = 1 := by
        have hsub : H.neighborFinset w.1 ⊆ {u} := by
          intro z hz
          exact Finset.mem_singleton.mpr (hw_nb z ((SimpleGraph.mem_neighborFinset H w.1 z).mp hz))
        have hle1 : H.degree w.1 ≤ 1 := (Finset.card_le_card hsub).trans (by simp)
        have hge1 := hnoiso w.1
        omega
      have hu_deg1 : H.degree u = 1 := by
        have := hmin_all w.1; omega
      have hu_adj_w : H.Adj u w.1 := by
        have hpos := hnoiso w.1
        rw [SimpleGraph.degree, Finset.card_pos] at hpos
        obtain ⟨z, hz⟩ := hpos
        have hadj := (SimpleGraph.mem_neighborFinset H w.1 z).mp hz
        have hzu := hw_nb z hadj
        subst hzu
        exact (H.adj_comm _ _).mp hadj
      have hu_nb : ∀ z : W, H.Adj u z → z = w.1 := by
        intro z hz
        have h1 : w.1 ∈ H.neighborFinset u := (SimpleGraph.mem_neighborFinset H u w.1).mpr hu_adj_w
        have h2 : z ∈ H.neighborFinset u := (SimpleGraph.mem_neighborFinset H u z).mpr hz
        have hcard1 : (H.neighborFinset u).card = 1 := hu_deg1
        rw [Finset.card_eq_one] at hcard1
        obtain ⟨t, ht⟩ := hcard1
        rw [ht, Finset.mem_singleton] at h1 h2
        exact h2.trans h1.symm
      have hT_closed : ∀ x y : W, H.Adj x y → (x ∈ ({u, w.1} : Set W) ↔ y ∈ ({u, w.1} : Set W)) := by
        intro x y hxy
        constructor
        · rintro (rfl | rfl)
          · exact Or.inr (hu_nb y hxy)
          · exact Or.inl (hw_nb y hxy)
        · rintro (rfl | rfl)
          · exact Or.inr (hu_nb x ((H.adj_comm _ _).mp hxy))
          · exact Or.inl (hw_nb x ((H.adj_comm _ _).mp hxy))
      have hcard_le2 : n ≤ 2 := by
        have hsub : (Finset.univ : Finset W) ⊆ {u, w.1} := by
          intro z _
          obtain ⟨p⟩ := hconn.preconnected u z
          have hzT := walk_mem_of_closed hT_closed p (Or.inl rfl)
          simpa using hzT
        calc n = (Finset.univ : Finset W).card := (Finset.card_univ).symm
          _ ≤ ({u, w.1} : Finset W).card := Finset.card_le_card hsub
          _ ≤ 2 := Finset.card_le_two
      omega
    have hm'_eq : H'.edgeSet.ncard + δ = m := by
      rw [← hm_eq]; exact hedge_del H u
    have hm'_pos : 1 ≤ H'.edgeSet.ncard := by
      have h1 := card_le_two_mul_edges' H' hnoiso'
      have hcard' : Fintype.card ↑{w : W | w ≠ u} = n - 1 := by
        change Fintype.card {x : W // x ≠ u} = n - 1
        rw [Fintype.card_subtype_compl, show Fintype.card {x : W // x = u} = 1 from Fintype.card_unique]
      omega
    -- Apply IH to H'
    have hih' := ih H'.edgeSet.ncard (by omega) hm'_pos V {x : W // x ≠ u} C H' hnoiso' rfl
      (by nlinarith)
    rcases hih' with hC | hf'
    · exact hnoC hC
    obtain ⟨f'⟩ := hf'
    -- Define img, R, Y
    let img : Finset V := Finset.univ.image (fun x : {w : W // w ≠ u} => f' x)
    let R : Finset V := Finset.univ \ img
    let Y : Finset V := (H.neighborFinset u).attach.image
      (fun x => f' ⟨x.1, (H.ne_of_adj ((SimpleGraph.mem_neighborFinset H u x.1).mp x.2)).symm⟩)
    have himg_card : img.card = n - 1 := by
      dsimp only [img]
      rw [Finset.card_image_of_injective Finset.univ
        (show Function.Injective (fun x : {w : W // w ≠ u} => f' x) from fun a b h => f'.injective h),
        Finset.card_univ, Fintype.card_subtype_compl,
        show Fintype.card {x : W // x = u} = 1 from Fintype.card_unique]
    have hR_card : (ℓ - 1) * m + 2 ≤ R.card + n := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, himg_card]
      omega
    have hY_card : Y.card = δ := by
      rw [Finset.card_image_of_injective]
      · rw [Finset.card_attach]; rfl
      · intro a b hab
        have hsub := f'.injective hab
        exact Subtype.ext (congrArg (fun z : {w : W // w ≠ u} => z.1) hsub)
    have hY_ne : Y.Nonempty := Finset.card_pos.mp (by omega)
    -- Every z ∈ R has a Red neighbor in Y (otherwise extend f' by u ↦ z)
    have hcov : ∀ z ∈ R, ∃ y ∈ Y, C.Adj y z := by
      intro z hzR
      by_contra hno_red
      push Not at hno_red
      apply hnoH
      let φ : W → V := fun w => if hw : w = u then z else f' ⟨w, hw⟩
      have hφ_inj : Function.Injective φ := by
        intro a b hab
        by_cases ha : a = u <;> by_cases hb : b = u
        · exact ha.trans hb.symm
        · exfalso
          simp only [φ, ha, hb, ↓reduceDIte] at hab
          have h1 : f' ⟨b, hb⟩ ∈ img := Finset.mem_image.mpr ⟨⟨b, hb⟩, Finset.mem_univ _, rfl⟩
          rw [← hab] at h1
          exact (Finset.mem_sdiff.mp hzR).2 h1
        · exfalso
          simp only [φ, ha, hb, ↓reduceDIte] at hab
          have h1 : f' ⟨a, ha⟩ ∈ img := Finset.mem_image.mpr ⟨⟨a, ha⟩, Finset.mem_univ _, rfl⟩
          rw [hab] at h1
          exact (Finset.mem_sdiff.mp hzR).2 h1
        · simp only [φ, ha, hb, ↓reduceDIte] at hab
          exact congrArg (fun x : {w : W // w ≠ u} => x.1) (f'.injective hab)
      refine ⟨{
        toHom := {
          toFun := φ
          map_rel' := by
            intro a b hab
            by_cases ha : a = u
            · subst ha
              have hb : b ≠ a := (H.ne_of_adj hab).symm
              simp only [φ, hb, ↓reduceDIte]
              have hbY : f' ⟨b, hb⟩ ∈ Y := Finset.mem_image.mpr
                ⟨⟨b, (SimpleGraph.mem_neighborFinset H a b).mpr hab⟩, Finset.mem_attach _ _, rfl⟩
              have hne : z ≠ f' ⟨b, hb⟩ := fun heq =>
                (Finset.mem_sdiff.mp hzR).2 (heq ▸ Finset.mem_image.mpr ⟨⟨b, hb⟩, Finset.mem_univ _, rfl⟩)
              exact ⟨hne, fun hC => hno_red _ hbY ((C.adj_comm _ _).mp hC)⟩
            · by_cases hb : b = u
              · subst hb
                simp only [φ, ha, ↓reduceDIte]
                have haY : f' ⟨a, ha⟩ ∈ Y := Finset.mem_image.mpr
                  ⟨⟨a, (SimpleGraph.mem_neighborFinset H b a).mpr ((H.adj_comm _ _).mp hab)⟩,
                    Finset.mem_attach _ _, rfl⟩
                have hne : f' ⟨a, ha⟩ ≠ z := fun heq =>
                  (Finset.mem_sdiff.mp hzR).2 (heq ▸ Finset.mem_image.mpr ⟨⟨a, ha⟩, Finset.mem_univ _, rfl⟩)
                exact ⟨hne, hno_red _ haY⟩
              · simp only [φ, ha, hb, ↓reduceDIte]
                exact f'.toHom.map_rel' (a := ⟨a, ha⟩) (b := ⟨b, hb⟩) hab }
        injective' := hφ_inj }⟩
    -- Pigeonhole gives v ∈ Y with Red neighborhood S_star ⊆ R
    obtain ⟨v, _, hv_deg⟩ := exists_high_red_degree C Y R hY_ne hcov
    set S_star : Finset V := R.filter (fun z => C.Adj v z)
    rw [hY_card] at hv_deg
    have hnoP : ¬ (SimpleGraph.pathGraph (ℓ - 1)).IsContained (C.induce (S_star : Set V)) :=
      hno_path_nbhd C (by omega) hnoC v (S_star : Set V) (fun x hx => (Finset.mem_filter.mp hx).2)
    -- Case δ = 1: immediate contradiction via ramsey_path_general
    by_cases hδ_eq1 : δ = 1
    · have hS_card : (ℓ - 2) * (n - 1) + 1 ≤ Fintype.card ↥(S_star : Set V) := by
        simp only [Finset.coe_sort_coe, Fintype.card_coe]
        have h1 : R.card ≤ S_star.card := by simpa [hδ_eq1] using hv_deg
        have h2 : (ℓ - 1) * (n - 1) ≤ (ℓ - 1) * m := Nat.mul_le_mul_left _ (by omega)
        have h3 : (ℓ - 1) * (n - 1) = (ℓ - 2) * (n - 1) + (n - 1) := by
          have : ℓ - 1 = (ℓ - 2) + 1 := by omega
          rw [this, add_mul, one_mul]
        omega
      rcases E.ramsey_path_general (C.induce (S_star : Set V)) H (s := ℓ - 1)
        (by omega) (by omega) (by simpa [show ℓ - 1 - 1 = ℓ - 2 by omega] using hS_card) with
        hP | hH
      · exact hnoP hP
      · exact hnoH (isContained_compl_of_induce' hH)
    -- Now δ ≥ 2!
    have hδ2 : 2 ≤ δ := by omega
    have hdeg2 : ∀ w : W, 2 ≤ H.degree w := fun w => le_trans hδ2 (hmin_all w)
    -- Subcase n = 3: H ≃g C_3, discharged immediately by ramsey_cycle_C3!
    by_cases hn_eq3 : n = 3
    · obtain ⟨hm3, ⟨hiso⟩⟩ := hcard3 H hn_eq3 hdeg2
      have hm_is3 : m = 3 := hm_eq.symm.trans hm3
      have hV3 : 3 * ℓ - 2 ≤ Fintype.card V := by
        rw [hm_is3] at hcardV
        omega
      rcases E.ramsey_cycle_C3 C (by omega) hV3 with hC | hfC3
      · exact hnoC hC
      · obtain ⟨fC3⟩ := hfC3
        exact hnoH ⟨fC3.comp hiso.toCopy⟩
    -- Now n ≥ 4 and δ ≥ 2!
    have hn4 : 4 ≤ n := by omega
    have hndel : n * δ ≤ 2 * m := by
      have hsum := H.sum_degrees_eq_twice_card_edges
      rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset] at hm_eq
      have hle : n * δ ≤ ∑ w : W, H.degree w := by
        calc n * δ = ∑ _w : W, δ := by simp [hn_def]
          _ ≤ ∑ w : W, H.degree w := Finset.sum_le_sum (fun w _ => hmin_all w)
      omega
    have hχ_bounds := E.edge_lower_bound_chi H hdeg2
    rw [hm_eq] at hχ_bounds
    have hmn : n ≤ m := by omega
    -- Find Blue clique U₁ ⊆ S_star of size a = n / 2 + 1
    set a := n / 2 + 1 with ha_def
    have hS_clique_card : (ℓ - 2) * (a - 1) + 1 ≤ Fintype.card ↥(S_star : Set V) := by
      simp only [Finset.coe_sort_coe, Fintype.card_coe]
      have h2half : 2 * (a - 1) ≤ n := by omega
      have hmul1 : 2 * (δ * ((ℓ - 2) * (a - 1))) ≤ 2 * ((ℓ - 2) * m) := by
        calc 2 * (δ * ((ℓ - 2) * (a - 1)))
            = (ℓ - 2) * ((2 * (a - 1)) * δ) := by ring
          _ ≤ (ℓ - 2) * (n * δ) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h2half)
          _ ≤ (ℓ - 2) * (2 * m) := Nat.mul_le_mul_left _ hndel
          _ = 2 * ((ℓ - 2) * m) := by ring
      have hmul2 : δ * ((ℓ - 2) * (a - 1)) ≤ (ℓ - 2) * m := by omega
      have hlm : (ℓ - 2) * m + m = (ℓ - 1) * m := by
        have : ℓ - 1 = (ℓ - 2) + 1 := by omega
        rw [this, add_mul, one_mul]
      have hstrict : δ * ((ℓ - 2) * (a - 1)) < δ * S_star.card := by omega
      have hlt : (ℓ - 2) * (a - 1) < S_star.card := Nat.lt_of_mul_lt_mul_left hstrict
      omega
    rcases E.ramsey_path_clique (C.induce (S_star : Set V)) (s := ℓ - 1) (r := a)
      (by omega) (by omega) (by simpa [show ℓ - 1 - 1 = ℓ - 2 by omega] using hS_clique_card) with
      hP | ⟨U₁_sub, hU₁_sub_card, hU₁_sub_clique⟩
    · exact hnoP hP
    -- Map U₁_sub into Finset V
    let U₁ : Finset V := U₁_sub.image Subtype.val
    have hU₁_card : U₁.card = a := by
      rw [Finset.card_image_of_injective _ Subtype.val_injective, hU₁_sub_card]
    have hU₁_red : ∀ x ∈ U₁, C.Adj v x := by
      intro x hx
      obtain ⟨⟨y, hy⟩, _, rfl⟩ := Finset.mem_image.mp hx
      exact (Finset.mem_filter.mp hy).2
    have hv_not_U₁ : v ∉ U₁ := fun hv => C.ne_of_adj (hU₁_red v hv) rfl
    have hU₁_clique : ∀ x ∈ U₁, ∀ y ∈ U₁, x ≠ y → Cᶜ.Adj x y := by
      intro x hx y hy hxy
      obtain ⟨⟨x', hx'⟩, hxmem, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨⟨y', hy'⟩, hymem, rfl⟩ := Finset.mem_image.mp hy
      have hne : (⟨x', hx'⟩ : ↥(S_star : Set V)) ≠ ⟨y', hy'⟩ := fun h => hxy (congrArg Subtype.val h)
      have hadj := hU₁_sub_clique _ hxmem _ hymem hne
      rw [SimpleGraph.compl_adj] at hadj ⊢
      exact ⟨hxy, hadj.2⟩
    -- Partition V \ ({v} ∪ U₁) into Γ and U₂
    let rest : Finset V := Finset.univ \ insert v U₁
    let Γ : Finset V := rest.filter (fun x => ∃ w ∈ U₁, C.Adj x w)
    let U₂ : Finset V := rest \ Γ
    have hpart_card : Fintype.card V = 1 + U₁.card + Γ.card + U₂.card := by
      have h1 : (insert v U₁).card = 1 + U₁.card := by
        rw [Finset.card_insert_of_notMem hv_not_U₁]; omega
      have h2 : rest.card + (insert v U₁).card = Fintype.card V := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
        have : (insert v U₁).card ≤ Fintype.card V := Finset.card_le_univ _
        omega
      have h3 : U₂.card + Γ.card = rest.card := by
        have hsub : Γ ⊆ rest := Finset.filter_subset _ _
        rw [Finset.card_sdiff_of_subset hsub]
        have := Finset.card_le_card hsub
        omega
      omega
    -- Double-counting bipartition S_H of H
    obtain ⟨S_H, hSH_card, hSH_edges⟩ := E.exists_bipartition H (by omega) (by omega)
    set H₂ := H.induce (S_H : Set W)
    set e₂ := H₂.edgeSet.ncard
    have hcomp_card : U₁.card = (Finset.univ \ S_H).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hU₁_card, hSH_card]
      omega
    -- Upper bound |U₂| < max ((ℓ - 1) * e₂ + 1) S_H.card
    have hU₂_lt : U₂.card < max ((ℓ - 1) * e₂ + 1) S_H.card := by
      by_contra hge
      push Not at hge
      have h1 : (ℓ - 1) * e₂ + 1 ≤ U₂.card := le_trans (le_max_left _ _) hge
      have h2 : S_H.card ≤ U₂.card := le_trans (le_max_right _ _) hge
      have hH₂_copy : H₂.IsContained (C.induce (U₂ : Set V))ᶜ := by
        rcases Nat.eq_zero_or_pos e₂ with he0 | hepos
        · exact hzero_edges H₂ (C.induce (U₂ : Set V))ᶜ he0
            (by simpa only [Finset.coe_sort_coe, Fintype.card_coe] using h2)
        · obtain ⟨hact_noiso, hact_e⟩ := hact_props H₂
          have hih2 := ih e₂ (by omega) hepos ↥(U₂ : Set V)
            {x : ↥(S_H : Set W) // 0 < H₂.degree x} (C.induce (U₂ : Set V))
            (H₂.induce {x : ↥(S_H : Set W) | 0 < H₂.degree x}) hact_noiso hact_e
            (by simpa only [Finset.coe_sort_coe, Fintype.card_coe] using h1)
          rcases hih2 with hC2 | hcopy2
          · exact absurd (isContained_of_induce' hC2) hnoC
          · exact hact_ext H₂ (C.induce (U₂ : Set V))ᶜ
              (by simpa only [Finset.coe_sort_coe, Fintype.card_coe] using h2) hcopy2
      have hdisj12 : Disjoint U₁ U₂ := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        have hnot := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx2).1).2
        exact hnot (Finset.mem_insert_of_mem hx1)
      have hcross12 : ∀ x ∈ U₁, ∀ y ∈ U₂, Cᶜ.Adj x y := by
        intro x hx1 y hy2
        have hy_rest : y ∈ rest := (Finset.mem_sdiff.mp hy2).1
        have hy_notΓ : y ∉ Γ := (Finset.mem_sdiff.mp hy2).2
        have hne : x ≠ y := fun h => Finset.disjoint_left.mp hdisj12 hx1 (h ▸ hy2)
        refine ⟨hne, fun hCxy => hy_notΓ (Finset.mem_filter.mpr ⟨hy_rest, x, hx1, (C.adj_comm _ _).mp hCxy⟩)⟩
      exact hnoH (hclique_union H C S_H U₁ U₂ hdisj12 hcomp_card hU₁_clique hcross12 hH₂_copy)
    -- Chromatic number properties
    set χ := chiFn H
    have hχ2 : 2 ≤ χ := E.two_le_chi_of_edge H (by omega)
    have hχn : χ ≤ n := E.chi_le_card H
    have hv_not_Γ : v ∉ (Γ : Set V) := fun hv =>
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).2 (Finset.mem_insert_self v U₁)
    have hdisj_U₁_Γ : Disjoint (U₁ : Set V) (Γ : Set V) := by
      rw [Set.disjoint_left]
      intro x hx1 hxΓ
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hxΓ).1).2 (Finset.mem_insert_of_mem hx1)
    have hΓ_cov : ∀ x ∈ (Γ : Set V), ∃ w ∈ (U₁ : Set V), C.Adj x w := fun x hx =>
      (Finset.mem_filter.mp hx).2
    -- Final split: ℓ = 5 vs ℓ ≥ 7
    have hsum_part : (ℓ - 1) * m + 1 ≤ 1 + (n / 2 + 1) + Γ.card + U₂.card := by
      rw [← ha_def, ← hU₁_card, ← hpart_card]
      exact hcardV
    rcases hℓ_odd with rfl | hℓ7
    · -- Case ℓ = 5
      have hnoP4 := E.second_nbhd_no_P4 C hnoC v (U₁ : Set V) (Γ : Set V)
        hU₁_red hv_not_Γ hdisj_U₁_Γ hΓ_cov
      have hΓ_bound : Γ.card + 1 ≤ n + 2 * (χ - 1) := by
        by_contra hbig
        push Not at hbig
        have hrc := E.ramsey_path_of_colorable (C.induce (Γ : Set V)) H (s := 4) (t := χ)
          (by omega) (by omega) (E.chi_colorable H)
          (by simp only [Finset.coe_sort_coe, Fintype.card_coe]; omega)
        rcases hrc with hP4 | hH
        · exact hnoP4 hP4
        · exact hnoH (isContained_compl_of_induce' hH)
      have hU₂_bound : U₂.card + 1 ≤ m := by
        rcases lt_max_iff.mp hU₂_lt with hlt1 | hlt2
        · omega
        · omega
      exact harith5 (by omega) hχ2 hχ_bounds.1 hχ_bounds.2 hU₂_bound hΓ_bound hsum_part
    · -- Case ℓ ≥ 7
      have hnoP := E.second_nbhd_no_P_succ C hℓ7 hnoC v (U₁ : Set V) (Γ : Set V)
        hU₁_red hv_not_Γ hdisj_U₁_Γ hΓ_cov
      have hΓ_bound : Γ.card + 1 ≤ n + (ℓ - 1) * (χ - 1) := by
        by_contra hbig
        push Not at hbig
        have hsub : ℓ + 1 - 2 = ℓ - 1 := by omega
        have hrc := E.ramsey_path_of_colorable (C.induce (Γ : Set V)) H (s := ℓ + 1) (t := χ)
          (by omega) (by omega) (E.chi_colorable H)
          (by simp only [Finset.coe_sort_coe, Fintype.card_coe, hsub]; omega)
        rcases hrc with hP | hH
        · exact hnoP hP
        · exact hnoH (isContained_compl_of_induce' hH)
      have hU₂_bound : 4 * U₂.card + (ℓ - 1) ≤ (ℓ - 1) * m := by
        rcases lt_max_iff.mp hU₂_lt with hlt1 | hlt2
        · have hle : U₂.card ≤ (ℓ - 1) * e₂ := by omega
          have h4e : 4 * e₂ + 1 ≤ m := by omega
          have hmul : (ℓ - 1) * (4 * e₂ + 1) ≤ (ℓ - 1) * m := Nat.mul_le_mul_left _ h4e
          linarith
        · have h4u : 4 * U₂.card + 4 ≤ 2 * m := by omega
          have h6 : 6 ≤ ℓ - 1 := by omega
          have hmul : 6 * (m - 1) ≤ (ℓ - 1) * (m - 1) := Nat.mul_le_mul_right _ h6
          have hmul2 : (ℓ - 1) * (m - 1) + (ℓ - 1) = (ℓ - 1) * m := by
            have : (m - 1) + 1 = m := by omega
            calc (ℓ - 1) * (m - 1) + (ℓ - 1) = (ℓ - 1) * ((m - 1) + 1) := by ring
              _ = (ℓ - 1) * m := by rw [this]
          omega
      exact harith7 hℓ7 hn4 hχ2 hχn hχ_bounds.1 hχ_bounds.2 hU₂_bound hΓ_bound hsum_part

end


@[category API, AMS 5]
private lemma erdos_569_upper_bound :
    ∀ (k : ℕ) (_ : 1 ≤ k) (m : ℕ) (_ : 1 ≤ m)
      (W : Type) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
      (∀ v, 0 < H.degree v) → H.edgeSet.ncard = m →
      ∀ (C : SimpleGraph (Fin ((2 * k + 1) * m))),
        (SimpleGraph.cycleGraph (2 * k + 1)).IsContained C ∨ H.IsContained Cᶜ := by
  intro k hk m hm W _ H _ hnoiso hm_eq C
  rcases Nat.eq_or_lt_of_le hk with rfl | hk2
  · have hcard : 3 * H.edgeSet.ncard ≤ Fintype.card (Fin ((2 * 1 + 1) * m)) := by
      rw [hm_eq, Fintype.card_fin]
    exact ramsey_C3_le_three_mul C H hnoiso (hm_eq.symm ▸ hm) hcard
  · have hℓ_odd : 2 * k + 1 = 5 ∨ 7 ≤ 2 * k + 1 := by omega
    have hcard : (2 * k + 1 - 1) * m + 1 ≤ Fintype.card (Fin ((2 * k + 1) * m)) := by
      rw [Fintype.card_fin]
      have h1 : (2 * k + 1 - 1) * m + m = (2 * k + 1) * m := by
        have : 2 * k + 1 - 1 + 1 = 2 * k + 1 := by omega
        calc (2 * k + 1 - 1) * m + m = (2 * k + 1 - 1 + 1) * m := by ring
          _ = (2 * k + 1) * m := by rw [this]
      omega
    let E : ExternalLemmas.{0, 0} (fun {W} [Fintype W] H => chi H) := {
      isColorable := @IsColorable
      chi_colorable := @chi_colorable
      chi_le_card := @chi_le_card
      two_le_chi_of_edge := @two_le_chi_of_edge
      cycleGraph_of_cycle := @cycleGraph_isContained_of_cycle
      ramsey_path_of_colorable := @ramsey_path_of_colorable
      ramsey_path_general := @ramsey_path_general
      ramsey_path_clique := @ramsey_path_clique
      edge_lower_bound_chi := @edge_lower_bound_chi
      card_le_edges_add_one := @card_le_edgeSet_ncard_add_one_of_connected
      ramsey_cycle_C3 := @ramsey_cycle_C3
      second_nbhd_no_P4 := @second_nbhd_no_P4_of_C5_free
      second_nbhd_no_P_succ := @second_nbhd_no_P_succ_of_C_free
      exists_bipartition := @exists_bipartition_small_edges
    }
    exact ramsey_odd_cycle_ge_five E
      (@edgeSet_ncard_induce_ne)
      (@edgeSet_ncard_partition_no_cross)
      (fun {_V} C {ℓ} hℓ hnoC v S hS => no_pathGraph_pred_in_nbhd C hℓ
        (cycleGraph_isContained_of_cycle hℓ) hnoC v S hS)
      (@card_three_min_deg_two)
      (@active_induce_props)
      (@isContained_of_active_isContained)
      (@isContained_of_zero_edges)
      (@isContained_of_clique_union_induce)
      (@arith_contradiction_five)
      (@arith_contradiction_ge_seven)
      (by omega : 5 ≤ 2 * k + 1) hℓ_odd m hm (Fin ((2 * k + 1) * m)) W C H hnoiso hm_eq hcard

end Erdos569Proof

namespace Erdos569

def erdos_569.answer (k : ℕ) : ℝ := 2 * (k : ℝ) + 1

/--
Let $k\geq 1$. What is the best possible $c_k$ such that
$$R(C_{2k+1},H)\leq c_k m$$
for any graph $H$ on $m$ edges without isolated vertices?

This problem is #34 in Ramsey Theory in the graphs problem collection.
-/
@[category research solved, question value, AMS 5]
theorem erdos_569 :
    ∀ (k : ℕ) (_hk : 1 ≤ k),
      sInf {C : ℝ | 0 < C ∧
        ∀ (m : ℕ) (W : Type) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
          (∀ v, 0 < H.degree v) →
          H.edgeSet.ncard = m →
          (SimpleGraph.graphRamsey (SimpleGraph.cycleGraph (2 * k + 1)) H : ℝ) ≤ C * m} =
            erdos_569.answer k := by
  intro k hk
  rw [Erdos569Proof.erdos_569_of_upper_bound Erdos569Proof.erdos_569_upper_bound k hk]
  simp [erdos_569.answer]

end Erdos569
