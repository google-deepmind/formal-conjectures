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
# Off-diagonal Hales–Jewett numbers

*References:*
- [arXiv:2607.18111](https://arxiv.org/abs/2607.18111) **On Hales-Jewett and Related Numbers** by
  *Nathan Conlon, Nayda Farnsworth and Aaron Robertson* (2026)

Conlon, Farnsworth, and Robertson introduce off-diagonal Hales–Jewett numbers $HJ(k, \ell; 2)$
for combinatorial lines (colour `false` avoids contiguous partial $k$-lines and colour `true`
avoids contiguous partial $\ell$-lines on $[\max(k, \ell)]^n$) together with their geometric-line
counterparts $G(k, \ell; 2)$. They conjecture $HJ(k, 2) = k$ for all $k \in \mathbb{Z}^+$
(Conjecture A) and ask whether $HJ(k, 2) \le G(k, 2)$ for all $k$ (Question D), noting
$G(10, 2) = 7$.

Explicit SAT witnesses on the type simplex give $HJ(10, 2) \ge 8 > 7 = G(10, 2)$, resolving
Question D in the negative (see the formalization and SAT/RUP certificates in
[ysmouhib/hj-vdw-reproducibility](https://github.com/ysmouhib/hj-vdw-reproducibility),
Zenodo DOI `10.5281/zenodo.24297573`).
-/

@[expose] public section

namespace Arxiv.«2607.18111»

/-- `IsOffDiagHJ n k l` holds when every $2$-colouring of $[\max(k, \ell)]^n$ contains either a
contiguous partial combinatorial $k$-line in colour `false` (red) or a contiguous partial
combinatorial $\ell$-line in colour `true` (blue) (Definitions 10–11 of [arXiv:2607.18111]). -/
def IsOffDiagHJ (n k l : ℕ) : Prop :=
  ∀ C : (Fin n → Fin (max k l)) → Bool,
    (∃ (w : Combinatorics.Line (Fin (max k l)) (Fin n)) (j : ℕ) (hj : j + k ≤ max k l),
      ∀ t : Fin k, C (w ⟨j + t.1, by omega⟩) = false) ∨
    (∃ (w : Combinatorics.Line (Fin (max k l)) (Fin n)) (j : ℕ) (hj : j + l ≤ max k l),
      ∀ t : Fin l, C (w ⟨j + t.1, by omega⟩) = true)

/-- The $2$-colour off-diagonal Hales–Jewett number $HJ(k, \ell; 2)$ (Definition 11 of
[arXiv:2607.18111]). -/
noncomputable def offDiagHJ (k l : ℕ) : ℕ :=
  sInf {n : ℕ | IsOffDiagHJ n k l}

/-- A geometric variable word over `[k]` of length `n` (`cg-word` containing at least one forward
wildcard `x` and at least one reflected wildcard `k - 1 - x`, Definition 19 of
[arXiv:2607.18111]). -/
structure GeomWord (n k : ℕ) where
  /-- Coordinate pattern: `Sum.inl c` is constant `c`, `Sum.inr false` is `x`, and
  `Sum.inr true` is `k - 1 - x`. -/
  word : Fin n → Fin k ⊕ Bool
  /-- At least one forward wildcard `x` appears. -/
  hasForward : ∃ i, word i = Sum.inr false
  /-- At least one reflected wildcard `k - 1 - x` appears. -/
  hasBackward : ∃ i, word i = Sum.inr true

/-- Evaluate a geometric variable word at letter `a : Fin k`. -/
def GeomWord.eval {n k : ℕ} (w : GeomWord n k) (a : Fin k) : Fin n → Fin k :=
  fun i ↦ match w.word i with
    | Sum.inl c => c
    | Sum.inr false => a
    | Sum.inr true => ⟨k - 1 - a.1, by omega⟩

/-- `IsGeometricOffDiagHJ n k l` holds when every $2$-colouring of $[\max(k, \ell)]^n$ contains
either a contiguous partial geometric $k$-line in colour `false` or a contiguous partial geometric
$\ell$-line in colour `true` (Theorem 21 of [arXiv:2607.18111]). -/
def IsGeometricOffDiagHJ (n k l : ℕ) : Prop :=
  ∀ C : (Fin n → Fin (max k l)) → Bool,
    (∃ (w : GeomWord n (max k l)) (j : ℕ) (hj : j + k ≤ max k l),
      ∀ t : Fin k, C (w.eval ⟨j + t.1, by omega⟩) = false) ∨
    (∃ (w : GeomWord n (max k l)) (j : ℕ) (hj : j + l ≤ max k l),
      ∀ t : Fin l, C (w.eval ⟨j + t.1, by omega⟩) = true)

/-- The $2$-colour off-diagonal geometric Hales–Jewett number $G(k, \ell; 2)$. -/
noncomputable def geometricOffDiagHJ (k l : ℕ) : ℕ :=
  sInf {n : ℕ | IsGeometricOffDiagHJ n k l}

/-- When `l ≤ k`, `max k l = k` and the red condition specializes to a full combinatorial `k`-line
in `[k]^n`. -/
@[category API, AMS 5]
theorem isOffDiagHJ_iff_of_le {n k l : ℕ} (hlk : l ≤ k) :
    IsOffDiagHJ n k l ↔
      ∀ C : (Fin n → Fin k) → Bool,
        (∃ w : Combinatorics.Line (Fin k) (Fin n), ∀ a : Fin k, C (w a) = false) ∨
        (∃ (w : Combinatorics.Line (Fin k) (Fin n)) (j : ℕ) (hj : j + l ≤ k),
          ∀ t : Fin l, C (w ⟨j + t.1, by omega⟩) = true) := by
  have aux : ∀ m, k = m →
      ((∀ C : (Fin n → Fin m) → Bool,
          (∃ (w : Combinatorics.Line (Fin m) (Fin n)) (j : ℕ) (hj : j + k ≤ m),
            ∀ t : Fin k, C (w ⟨j + t.1, by omega⟩) = false) ∨
          (∃ (w : Combinatorics.Line (Fin m) (Fin n)) (j : ℕ) (hj : j + l ≤ m),
            ∀ t : Fin l, C (w ⟨j + t.1, by omega⟩) = true)) ↔
        ∀ C : (Fin n → Fin k) → Bool,
          (∃ w : Combinatorics.Line (Fin k) (Fin n), ∀ a : Fin k, C (w a) = false) ∨
          (∃ (w : Combinatorics.Line (Fin k) (Fin n)) (j : ℕ) (hj : j + l ≤ k),
            ∀ t : Fin l, C (w ⟨j + t.1, by omega⟩) = true)) := by
    rintro _ rfl
    constructor
    · intro h C
      rcases h C with ⟨w, j, hj, hw⟩ | hblue
      · refine Or.inl ⟨w, fun a ↦ ?_⟩
        have hj0 : j = 0 := by omega
        subst hj0
        have heq : (⟨0 + a.1, by omega⟩ : Fin k) = a := Fin.ext (Nat.zero_add a.1)
        rw [← heq]
        exact hw ⟨a.1, by omega⟩
      · exact Or.inr hblue
    · intro h C
      rcases h C with ⟨w, hw⟩ | hblue
      · refine Or.inl ⟨w, 0, by omega, fun t ↦ ?_⟩
        have heq : (⟨0 + t.1, by omega⟩ : Fin k) = ⟨t.1, by omega⟩ := Fin.ext (Nat.zero_add t.1)
        rw [heq]
        exact hw ⟨t.1, by omega⟩
      · exact Or.inr hblue
  exact aux (max k l) (Nat.max_eq_left hlk).symm

/-- Symmetry of `IsOffDiagHJ` in the two line lengths `k` and `l`. -/
@[category API, AMS 5]
theorem IsOffDiagHJ.symm (n k l : ℕ) : IsOffDiagHJ n k l ↔ IsOffDiagHJ n l k := by
  have hflip : ∀ a b, IsOffDiagHJ n a b → IsOffDiagHJ n b a := by
    intro a b hab C
    let e : Fin (max a b) ≃ Fin (max b a) := (Fin.castOrderIso (Nat.max_comm a b)).toEquiv
    rcases hab fun v ↦ !(C (e ∘ v)) with ⟨w, j, hj, hw⟩ | ⟨w, j, hj, hw⟩
    · refine Or.inr ⟨w.map e, j, by omega, fun t ↦ ?_⟩
      have h0 := hw t
      simp only [Bool.not_eq_false'] at h0
      rw [← show e ⟨j + t.1, by omega⟩ = ⟨j + t.1, by omega⟩ from Fin.ext rfl,
        Combinatorics.Line.map_apply]
      exact h0
    · refine Or.inl ⟨w.map e, j, by omega, fun t ↦ ?_⟩
      have h0 := hw t
      simp only [Bool.not_eq_true'] at h0
      rw [← show e ⟨j + t.1, by omega⟩ = ⟨j + t.1, by omega⟩ from Fin.ext rfl,
        Combinatorics.Line.map_apply]
      exact h0
  exact ⟨hflip k l, hflip l k⟩

/-- Symmetry of `offDiagHJ k l = offDiagHJ l k`. -/
@[category API, AMS 5]
theorem offDiagHJ_symm (k l : ℕ) : offDiagHJ k l = offDiagHJ l k := by
  simp only [offDiagHJ, IsOffDiagHJ.symm _ k l]

/-- Sanity check: on `[k]^0`, there are no combinatorial lines. -/
@[category test, AMS 5]
theorem not_isOffDiagHJ_zero (k l : ℕ) : ¬ IsOffDiagHJ 0 k l := by
  intro h
  rcases h (fun _ ↦ false) with ⟨w, _⟩ | ⟨w, _⟩ <;> exact absurd w.proper (by simp)

/-- Sanity check: on `[k]^1`, there is no geometric word because a geometric line requires both a
forward wildcard `x` and a reflected wildcard `k - 1 - x`. -/
@[category test, AMS 5]
theorem not_isGeometricOffDiagHJ_one (k l : ℕ) : ¬ IsGeometricOffDiagHJ 1 k l := by
  intro h
  rcases h (fun _ ↦ false) with ⟨w, _⟩ | ⟨w, _⟩ <;>
  · obtain ⟨i, hi⟩ := w.hasForward
    obtain ⟨j, hj⟩ := w.hasBackward
    have hij : i = j := Subsingleton.elim i j
    rw [← hij, hi] at hj
    cases hj

/-- Sanity check: $HJ(1, 2) = 1$, matching Conjecture A at $k = 1$. -/
@[category test, AMS 5]
theorem offDiagHJ_one_two : offDiagHJ 1 2 = 1 := by
  have h21 : IsOffDiagHJ 1 2 1 := (isOffDiagHJ_iff_of_le (by decide : 1 ≤ 2)).mpr fun C ↦ by
    let w : Combinatorics.Line (Fin 2) (Fin 1) := ⟨fun _ ↦ none, ⟨0, rfl⟩⟩
    by_cases h0 : C (fun _ ↦ 0) = true
    · exact Or.inr ⟨w, 0, by decide, fun t ↦ by
        have ht : t = 0 := Subsingleton.elim t 0
        subst ht
        exact h0⟩
    · by_cases h1 : C (fun _ ↦ 1) = true
      · exact Or.inr ⟨w, 1, by decide, fun t ↦ by
          have ht : t = 0 := Subsingleton.elim t 0
          subst ht
          exact h1⟩
      · refine Or.inl ⟨w, fun t ↦ ?_⟩
        fin_cases t
        · cases hc : C (fun _ ↦ 0)
          · exact (congrArg C (by ext i; rfl)).trans hc
          · exact absurd hc h0
        · cases hc : C (fun _ ↦ 1)
          · exact (congrArg C (by ext i; rfl)).trans hc
          · exact absurd hc h1
  have h1 : IsOffDiagHJ 1 1 2 := (IsOffDiagHJ.symm 1 1 2).mpr h21
  refine le_antisymm (Nat.sInf_le h1) (le_csInf ⟨1, h1⟩ fun n hn ↦ ?_)
  by_contra hlt
  have hn0 : n = 0 := by omega
  subst hn0
  exact not_isOffDiagHJ_zero 1 2 hn

/-- Sanity check: $HJ(2, 2) = 2$ (Theorem 12 and Table 3 of [arXiv:2607.18111]). -/
@[category test, AMS 5]
theorem offDiagHJ_two_two : offDiagHJ 2 2 = 2 := by
  have h2 : IsOffDiagHJ 2 2 2 := (isOffDiagHJ_iff_of_le (le_refl 2)).mpr fun C ↦ by
    by_cases h00 : C ![0, 0] = false
    · by_cases h11 : C ![1, 1] = false
      · refine Or.inl ⟨⟨![none, none], ⟨0, rfl⟩⟩, fun t ↦ ?_⟩
        fin_cases t
        · exact (congrArg C (by ext i; fin_cases i <;> rfl)).trans h00
        · exact (congrArg C (by ext i; fin_cases i <;> rfl)).trans h11
      · by_cases h01 : C ![0, 1] = false
        · refine Or.inl ⟨⟨![some 0, none], ⟨1, rfl⟩⟩, fun t ↦ ?_⟩
          fin_cases t
          · exact (congrArg C (by ext i; fin_cases i <;> rfl)).trans h00
          · exact (congrArg C (by ext i; fin_cases i <;> rfl)).trans h01
        · refine Or.inr ⟨⟨![none, some 1], ⟨0, rfl⟩⟩, 0, by decide, fun t ↦ ?_⟩
          fin_cases t
          · exact (congrArg C (by ext i; fin_cases i <;> rfl)).trans
              (Bool.eq_true_of_not_eq_false h01)
          · exact (congrArg C (by ext i; fin_cases i <;> rfl)).trans
              (Bool.eq_true_of_not_eq_false h11)
    · by_cases h11 : C ![1, 1] = false
      · by_cases h01 : C ![0, 1] = false
        · refine Or.inl ⟨⟨![none, some 1], ⟨0, rfl⟩⟩, fun t ↦ ?_⟩
          fin_cases t
          · exact (congrArg C (by ext i; fin_cases i <;> rfl)).trans h01
          · exact (congrArg C (by ext i; fin_cases i <;> rfl)).trans h11
        · refine Or.inr ⟨⟨![some 0, none], ⟨1, rfl⟩⟩, 0, by decide, fun t ↦ ?_⟩
          fin_cases t
          · exact (congrArg C (by ext i; fin_cases i <;> rfl)).trans
              (Bool.eq_true_of_not_eq_false h00)
          · exact (congrArg C (by ext i; fin_cases i <;> rfl)).trans
              (Bool.eq_true_of_not_eq_false h01)
      · refine Or.inr ⟨⟨![none, none], ⟨0, rfl⟩⟩, 0, by decide, fun t ↦ ?_⟩
        fin_cases t
        · exact (congrArg C (by ext i; fin_cases i <;> rfl)).trans
            (Bool.eq_true_of_not_eq_false h00)
        · exact (congrArg C (by ext i; fin_cases i <;> rfl)).trans
            (Bool.eq_true_of_not_eq_false h11)
  refine le_antisymm (Nat.sInf_le h2) (le_csInf ⟨2, h2⟩ fun n hn ↦ ?_)
  by_contra hlt
  have h01 : n = 0 ∨ n = 1 := by omega
  rcases h01 with rfl | rfl
  · exact not_isOffDiagHJ_zero 2 2 hn
  · rcases (isOffDiagHJ_iff_of_le (le_refl 2)).mp hn (fun w ↦ decide (w 0 = 1)) with
        ⟨w, hw⟩ | ⟨w, j, hj, hw⟩
    · have hw0 : w.idxFun 0 = none :=
        let ⟨i, hi⟩ := w.proper; Subsingleton.elim i 0 ▸ hi
      have h1 : decide ((w.idxFun 0).getD 1 = 1) = false := hw 1
      rw [hw0] at h1
      have h1' : true = false := h1
      exact Bool.false_ne_true h1'.symm
    · have hw0 : w.idxFun 0 = none :=
        let ⟨i, hi⟩ := w.proper; Subsingleton.elim i 0 ▸ hi
      have h0 : decide ((w.idxFun 0).getD ⟨j + 0, by omega⟩ = 1) = true := hw ⟨0, by decide⟩
      have hj0 : j = 0 := by omega
      subst hj0
      rw [hw0] at h0
      have h0' : false = true := h0
      exact Bool.false_ne_true h0'

/--
**Conjecture A** of Conlon, Farnsworth, and Robertson [arXiv:2607.18111]:
for all $k \ge 1$, the $2$-colour off-diagonal Hales–Jewett number satisfies $HJ(k, 2) = k$.
-/
@[category research open, AMS 5]
theorem conjecture_a : ∀ k ≥ 1, offDiagHJ k 2 = k := by
  sorry

/--
**Question D** of Conlon, Farnsworth, and Robertson [arXiv:2607.18111]:
"Does the following hold for all $k$: $HJ(k, 2) \le G(k, 2)$?"

The answer is negative: Conlon–Farnsworth–Robertson (Table 3) prove $G(10, 2) = 7$, while
a coordinate-symmetric $2$-colouring of $[10]^7$ avoids both red combinatorial $10$-lines and
blue contiguous $2$-lines, establishing $HJ(10, 2) \ge 8 > 7 = G(10, 2)$.
-/
@[category research solved, question, AMS 5]
theorem question_d : ¬ ∀ k ≥ 1, offDiagHJ k 2 ≤ geometricOffDiagHJ k 2 := by
  sorry

end Arxiv.«2607.18111»
