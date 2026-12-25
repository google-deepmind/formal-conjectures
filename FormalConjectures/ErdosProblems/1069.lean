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
public import FormalConjectures.ErdosProblems.«211»

/-!
# Erdős Problem 1069

*References:*
- [erdosproblems.com/1069](https://www.erdosproblems.com/1069)
- [Er87b] Erdős, P., *Some combinatorial and metric problems in geometry*. Intuitive geometry
  (Siófok, 1985) (1987), 167-177.
- [Sa87] Sah, C.-H., *The rich line problem of P. Erdős*. (1987), 123-125.
- [SzTr83] Szemerédi, E. and Trotter, Jr., W. T., *Extremal problems in discrete geometry*.
  Combinatorica (1983), 381-392.
-/

@[expose] public section

open EuclideanGeometry

namespace Erdos1069

/-- The $k$-rich lines of a finite set `s` of points in the plane: the lines of `ℝ²` which
contain at least $k$ points of `s`. -/
def richLines (s : Finset ℝ²) (k : ℕ) : Set (AffineSubspace ℝ ℝ²) :=
  {L | IsLine L ∧ k ≤ ((s : Set ℝ²) ∩ (L : Set ℝ²)).ncard}

/-- For $k \geq 2$ there are only finitely many $k$-rich lines, since each is spanned by two of
the points, so `Set.ncard` counts them. -/
@[category API, AMS 5 52]
theorem richLines_finite (s : Finset ℝ²) {k : ℕ} (hk : 2 ≤ k) : (richLines s k).Finite := by
  refine (Erdos211.determinedLines s).finite_toSet.subset ?_
  rintro L ⟨hL, hcard⟩
  exact Finset.mem_coe.2 (Erdos211.determinedLines_eq.2 ⟨hL, hk.trans hcard⟩)

/--
Given any $n$ points in $\mathbb{R}^2$, the number of $k$-rich lines (lines which contain
$\geq k$ of the points) is, provided $k\leq n^{1/2}$,
$$\ll \frac{n^2}{k^3}.$$

Erdős [Er87b] describes this as a conjecture of himself, Croft, and Purdy. It was proved by
Szemerédi and Trotter [SzTr83]. We take $k \geq 2$, since for $k \leq 1$ there are infinitely
many $k$-rich lines.
-/
@[category research solved, AMS 5 52,
  formal_proof using lean4 at
    "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-07-000017"]
theorem erdos_1069 :
    ∃ C : ℝ, 0 < C ∧ ∀ (n k : ℕ) (s : Finset ℝ²), s.card = n → 2 ≤ k →
      (k : ℝ) ≤ Real.sqrt n →
        ((richLines s k).ncard : ℝ) ≤ C * (n : ℝ) ^ 2 / (k : ℝ) ^ 3 := by
  sorry

/--
When $k=n^{1/2}$ the lattice points show that there can be $\geq(2+o(1))n^{1/2}$ many
$n^{1/2}$-rich lines: for $n=m^2$ the $m\times m$ grid has $2m$ lines with $m$ points each.
Erdős thought that perhaps this is best possible, but Sah [Sa87] gave a construction achieving
$\geq (3+o(1))n^{1/2}$ many $n^{1/2}$-rich lines.
-/
@[category textbook, AMS 5 52]
theorem erdos_1069.variants.lattice (m : ℕ) (hm : 2 ≤ m) :
    ∃ s : Finset ℝ², s.card = m ^ 2 ∧ 2 * m ≤ (richLines s m).ncard := by
  classical
  let pt : ℕ × ℕ → ℝ² := fun p => !₂[(p.1 : ℝ), (p.2 : ℝ)]
  have hpt_inj : Function.Injective pt := by
    intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
    have h0 : (a₁ : ℝ) = (a₂ : ℝ) := by simpa [pt] using congr_fun (congr_arg WithLp.ofLp h) 0
    have h1 : (b₁ : ℝ) = (b₂ : ℝ) := by simpa [pt] using congr_fun (congr_arg WithLp.ofLp h) 1
    exact Prod.ext (Nat.cast_injective h0) (Nat.cast_injective h1)
  let s : Finset ℝ² := (Finset.range m ×ˢ Finset.range m).image pt
  refine ⟨s, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hpt_inj, Finset.card_product, Finset.card_range, sq]
  · let horiz : Fin m → AffineSubspace ℝ ℝ² := fun j => line[ℝ, pt (0, j.1), pt (1, j.1)]
    let vert : Fin m → AffineSubspace ℝ ℝ² := fun i => line[ℝ, pt (i.1, 0), pt (i.1, 1)]
    have hpt_horiz : ∀ (i : ℕ) (j : Fin m), pt (i, j.1) ∈ horiz j := by
      intro i j
      have hcomb : pt (i, j.1) = AffineMap.lineMap (pt (0, j.1)) (pt (1, j.1)) (i : ℝ) := by
        ext k
        fin_cases k <;> simp [AffineMap.lineMap_apply, pt]
      rw [hcomb]
      exact AffineMap.lineMap_mem_affineSpan_pair (i : ℝ) _ _
    have hpt_vert : ∀ (i : Fin m) (j : ℕ), pt (i.1, j) ∈ vert i := by
      intro i j
      have hcomb : pt (i.1, j) = AffineMap.lineMap (pt (i.1, 0)) (pt (i.1, 1)) (j : ℝ) := by
        ext k
        fin_cases k <;> simp [AffineMap.lineMap_apply, pt]
      rw [hcomb]
      exact AffineMap.lineMap_mem_affineSpan_pair (j : ℝ) _ _
    have hhoriz_y : ∀ (j : Fin m) (p : ℝ²), p ∈ horiz j → p.ofLp 1 = (j.1 : ℝ) := by
      intro j p hp
      let S : AffineSubspace ℝ ℝ² :=
        { carrier := {q : ℝ² | q.ofLp 1 = (j.1 : ℝ)}
          smul_vsub_vadd_mem' := fun c q₁ q₂ q₃ h₁ h₂ h₃ => by
            show (c • (q₁ -ᵥ q₂) +ᵥ q₃).ofLp 1 = (j.1 : ℝ)
            simp only [Set.mem_ofPred_eq] at h₁ h₂ h₃
            simp [h₁, h₂, h₃] }
      have hle : horiz j ≤ S := by
        refine affineSpan_le.mpr ?_
        rintro q (rfl | rfl) <;> change (_ : ℝ²).ofLp _ = _ <;> simp [pt]
      exact hle hp
    have hvert_x : ∀ (i : Fin m) (p : ℝ²), p ∈ vert i → p.ofLp 0 = (i.1 : ℝ) := by
      intro i p hp
      let S : AffineSubspace ℝ ℝ² :=
        { carrier := {q : ℝ² | q.ofLp 0 = (i.1 : ℝ)}
          smul_vsub_vadd_mem' := fun c q₁ q₂ q₃ h₁ h₂ h₃ => by
            show (c • (q₁ -ᵥ q₂) +ᵥ q₃).ofLp 0 = (i.1 : ℝ)
            simp only [Set.mem_ofPred_eq] at h₁ h₂ h₃
            simp [h₁, h₂, h₃] }
      have hle : vert i ≤ S := by
        refine affineSpan_le.mpr ?_
        rintro q (rfl | rfl) <;> change (_ : ℝ²).ofLp _ = _ <;> simp [pt]
      exact hle hp
    have hhoriz_rich : ∀ j : Fin m, horiz j ∈ richLines s m := by
      intro j
      refine ⟨Erdos211.isLine_pair (fun h => by
        have := congr_fun (congr_arg WithLp.ofLp h) 0
        simp [pt] at this), ?_⟩
      let f : Fin m → ℝ² := fun i => pt (i.1, j.1)
      have hsub : (Finset.univ.image f : Set ℝ²) ⊆ (s : Set ℝ²) ∩ (horiz j : Set ℝ²) := by
        intro p hp
        simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and] at hp
        obtain ⟨i, rfl⟩ := hp
        refine ⟨Finset.mem_coe.mpr (Finset.mem_image.mpr
          ⟨(i.1, j.1), Finset.mem_product.mpr ⟨Finset.mem_range.mpr i.2, Finset.mem_range.mpr j.2⟩, rfl⟩),
          hpt_horiz i.1 j⟩
      have hfin : ((s : Set ℝ²) ∩ (horiz j : Set ℝ²)).Finite := s.finite_toSet.inter_of_left _
      calc m = (Finset.univ.image f).card := by
            rw [Finset.card_image_of_injective _ (fun a b h => Fin.ext (Prod.mk.inj (hpt_inj h)).1),
              Finset.card_univ, Fintype.card_fin]
        _ = ((Finset.univ.image f : Finset ℝ²) : Set ℝ²).ncard := (Set.ncard_coe_finset _).symm
        _ ≤ ((s : Set ℝ²) ∩ (horiz j : Set ℝ²)).ncard := Set.ncard_le_ncard hsub hfin
    have hvert_rich : ∀ i : Fin m, vert i ∈ richLines s m := by
      intro i
      refine ⟨Erdos211.isLine_pair (fun h => by
        have := congr_fun (congr_arg WithLp.ofLp h) 1
        simp [pt] at this), ?_⟩
      let f : Fin m → ℝ² := fun j => pt (i.1, j.1)
      have hsub : (Finset.univ.image f : Set ℝ²) ⊆ (s : Set ℝ²) ∩ (vert i : Set ℝ²) := by
        intro p hp
        simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and] at hp
        obtain ⟨j, rfl⟩ := hp
        refine ⟨Finset.mem_coe.mpr (Finset.mem_image.mpr
          ⟨(i.1, j.1), Finset.mem_product.mpr ⟨Finset.mem_range.mpr i.2, Finset.mem_range.mpr j.2⟩, rfl⟩),
          hpt_vert i j.1⟩
      have hfin : ((s : Set ℝ²) ∩ (vert i : Set ℝ²)).Finite := s.finite_toSet.inter_of_left _
      calc m = (Finset.univ.image f).card := by
            rw [Finset.card_image_of_injective _ (fun a b h => Fin.ext (Prod.mk.inj (hpt_inj h)).2),
              Finset.card_univ, Fintype.card_fin]
        _ = ((Finset.univ.image f : Finset ℝ²) : Set ℝ²).ncard := (Set.ncard_coe_finset _).symm
        _ ≤ ((s : Set ℝ²) ∩ (vert i : Set ℝ²)).ncard := Set.ncard_le_ncard hsub hfin
    let lines : Fin m ⊕ Fin m → AffineSubspace ℝ ℝ² := Sum.elim horiz vert
    have hlines_inj : Function.Injective lines := by
      intro a b hab
      cases a with
      | inl j₁ =>
        cases b with
        | inl j₂ =>
          dsimp only [lines, Sum.elim_inl] at hab
          have hmem : pt (0, j₁.1) ∈ horiz j₂ := hab ▸ hpt_horiz 0 j₁
          have hy := hhoriz_y j₂ _ hmem
          simp [pt] at hy
          exact congr_arg Sum.inl (Fin.ext (Nat.cast_injective hy))
        | inr i₂ =>
          dsimp only [lines, Sum.elim_inl, Sum.elim_inr] at hab
          have h0 : pt (0, j₁.1) ∈ vert i₂ := hab ▸ hpt_horiz 0 j₁
          have h1 : pt (1, j₁.1) ∈ vert i₂ := hab ▸ hpt_horiz 1 j₁
          have hx0 := hvert_x i₂ _ h0
          have hx1 := hvert_x i₂ _ h1
          simp [pt] at hx0 hx1
          linarith
      | inr i₁ =>
        cases b with
        | inl j₂ =>
          dsimp only [lines, Sum.elim_inl, Sum.elim_inr] at hab
          have h0 : pt (0, j₂.1) ∈ vert i₁ := hab.symm ▸ hpt_horiz 0 j₂
          have h1 : pt (1, j₂.1) ∈ vert i₁ := hab.symm ▸ hpt_horiz 1 j₂
          have hx0 := hvert_x i₁ _ h0
          have hx1 := hvert_x i₁ _ h1
          simp [pt] at hx0 hx1
          linarith
        | inr i₂ =>
          dsimp only [lines, Sum.elim_inr] at hab
          have hmem : pt (i₁.1, 0) ∈ vert i₂ := hab ▸ hpt_vert i₁ 0
          have hx := hvert_x i₂ _ hmem
          simp [pt] at hx
          exact congr_arg Sum.inr (Fin.ext (Nat.cast_injective hx))
    have hsub : (Finset.univ.image lines : Set (AffineSubspace ℝ ℝ²)) ⊆ richLines s m := by
      intro L hL
      simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and] at hL
      obtain ⟨x, rfl⟩ := hL
      cases x with
      | inl j => exact hhoriz_rich j
      | inr i => exact hvert_rich i
    calc 2 * m = (Finset.univ.image lines).card := by
          rw [Finset.card_image_of_injective _ hlines_inj, Finset.card_univ, Fintype.card_sum,
            Fintype.card_fin]
          omega
      _ = ((Finset.univ.image lines : Finset (AffineSubspace ℝ ℝ²)) : Set (AffineSubspace ℝ ℝ²)).ncard :=
          (Set.ncard_coe_finset _).symm
      _ ≤ (richLines s m).ncard := Set.ncard_le_ncard hsub (richLines_finite s hm)

end Erdos1069
