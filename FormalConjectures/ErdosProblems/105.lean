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
# Erdős Problem 105

*References:*
- [erdosproblems.com/105](https://www.erdosproblems.com/105)
- [Be83] Beck, József, *On the lattice property of the plane and some problems of Dirac, Motzkin
  and Erdős in combinatorial geometry*. Combinatorica (1983), 281-297.
- [ErPu95] Erdős, P. and Purdy, G., *Two combinatorial problems in the plane*. Discrete Comput.
  Geom. (1995), 441-443.
- [SzTr83] Szemerédi, Endre and Trotter, Jr., William T., *Extremal problems in discrete
  geometry*. Combinatorica (1983), 381-392.
-/

@[expose] public section

open EuclideanGeometry

namespace Erdos105

set_option linter.style.formal_proof_palomar false in
/--
Let $A,B\subset \mathbb{R}^2$ be disjoint sets of size $n$ and $n-3$ respectively, with not all
of $A$ contained on a single line. Is there a line which contains at least two points from $A$
and no points from $B$?

This has been disproved by Xichuan in the comments, who has found three explicit
counterexamples.
-/
@[category research solved, question, AMS 5 52, formal_proof using lean4 at "https://github.com/plby/lean-proofs/blob/main/src/v4.29.1/ErdosProblems/Erdos105.lean"]
theorem erdos_105 :
    ¬ ∀ A B : Finset ℝ², Disjoint A B → A.card = B.card + 3 →
      ¬ Collinear ℝ (A : Set ℝ²) →
      ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ ∀ b ∈ B, b ∉ line[ℝ, p, q] := by
  sorry

/-- The set $A$ of the counterexample to `erdos_105.variants.sub_four` (Core_65536, see below). -/
def subFourA : List (ℤ × ℤ) :=
  [(168, 0), (280, 560), (280, 140), (420, 630), (360, 240), (504, 672), (280, -280), (420, 0),
    (840, 840), (0, -840)]

/-- The set $B$ of the counterexample to `erdos_105.variants.sub_four`, with the two extra
points $(0, 0)$ and $(1, 0)$. -/
def subFourB : List (ℤ × ℤ) :=
  [(0, 420), (840, 3360), (336, 336), (280, 0), (420, 315), (-840, -2520), (0, 0), (1, 0)]

/--
A construction of Hickerson shows that this fails with $n-2$.

The proof below uses the counterexample to `erdos_105.variants.sub_four`, with two more points
added to $B$.
-/
@[category research solved, AMS 5 52]
theorem erdos_105.variants.hickerson : ¬ ∀ A B : Finset ℝ², Disjoint A B →
    A.card = B.card + 2 → ¬ Collinear ℝ (A : Set ℝ²) →
    ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ ∀ b ∈ B, b ∉ line[ℝ, p, q] := by
  let pt (p : ℤ × ℤ) : ℝ² := !₂[(p.1 : ℝ), p.2]
  have hpt : Function.Injective pt := fun p q h => by
    have h0 := congr_arg (· 0) h; have h1 := congr_arg (· 1) h
    simp [pt] at h0 h1
    exact Prod.ext (by exact_mod_cast h0) (by exact_mod_cast h1)
  -- `pt b` lies on the line through `pt p` and `pt q` iff the cross product vanishes.
  have iff_cross (p q b : ℤ × ℤ) (hpq : p ≠ q) : pt b ∈ line[ℝ, pt p, pt q] ↔
      (q.1 - p.1) * (b.2 - p.2) - (q.2 - p.2) * (b.1 - p.1) = 0 := by
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq, ← Int.cast_inj (α := ℝ)]
    push_cast
    constructor
    · rintro ⟨r, hr⟩
      have h0 := congr_arg (· 0) hr; have h1 := congr_arg (· 1) hr
      simp [pt, AffineMap.lineMap_apply] at h0 h1
      linear_combination ((q.2 : ℝ) - p.2) * h0 - ((q.1 : ℝ) - p.1) * h1
    · intro h
      have hD : ((q.1 : ℝ) - p.1) ^ 2 + ((q.2 : ℝ) - p.2) ^ 2 ≠ 0 := fun hD => hpq <| Prod.ext
        (by exact_mod_cast (sub_eq_zero.1 (by nlinarith : (q.1 : ℝ) - p.1 = 0)).symm)
        (by exact_mod_cast (sub_eq_zero.1 (by nlinarith : (q.2 : ℝ) - p.2 = 0)).symm)
      set t := (((b.1 : ℝ) - p.1) * (q.1 - p.1) + (b.2 - p.2) * (q.2 - p.2)) /
        (((q.1 : ℝ) - p.1) ^ 2 + (q.2 - p.2) ^ 2) with ht
      have ht0 : t * ((q.1 : ℝ) - p.1) + p.1 = b.1 := by
        rw [ht, div_mul_eq_mul_div, div_add' _ _ _ hD, div_eq_iff hD]
        linear_combination ((q.2 : ℝ) - p.2) * h
      have ht1 : t * ((q.2 : ℝ) - p.2) + p.2 = b.2 := by
        rw [ht, div_mul_eq_mul_div, div_add' _ _ _ hD, div_eq_iff hD]
        linear_combination (p.1 - (q.1 : ℝ)) * h
      refine ⟨t, ?_⟩
      ext i
      fin_cases i
      · simpa [pt, AffineMap.lineMap_apply] using ht0
      · simpa [pt, AffineMap.lineMap_apply] using ht1
  have key : subFourA.all (fun p => subFourA.all fun q => p == q || subFourB.any fun b =>
      (q.1 - p.1) * (b.2 - p.2) - (q.2 - p.2) * (b.1 - p.1) == 0) = true := by decide +kernel
  simp only [List.all_eq_true, Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at key
  intro h
  obtain ⟨x, hx, y, hy, hxy, hB⟩ :=
    h (subFourA.toFinset.image pt) (subFourB.toFinset.image pt)
    (by rw [Finset.disjoint_image hpt]; decide +kernel)
    (by rw [Finset.card_image_of_injective _ hpt, Finset.card_image_of_injective _ hpt]
        decide +kernel)
    (fun hcol => by
      have := (iff_cross (168, 0) (280, 560) (280, 140) (by decide)).1
        (hcol.mem_affineSpan_of_mem_of_ne
          (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (by decide +kernel)))
          (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (by decide +kernel)))
          (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (by decide +kernel))) (hpt.ne (by decide)))
      norm_num at this)
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hy
  have hpq : p ≠ q := fun e => hxy (e ▸ rfl)
  rcases key p (List.mem_toFinset.1 hp) q (List.mem_toFinset.1 hq) with e | ⟨b, hb, hc⟩
  · exact hpq e
  · exact hB (pt b) (Finset.mem_image_of_mem pt (List.mem_toFinset.2 hb))
      ((iff_cross p q b hpq).2 hc)

/--
A result independently proved by Beck [Be83] and Szemerédi and Trotter [SzTr83] (see [211])
implies it is true with $n-3$ replaced by $cn$ for some constant $c>0$.
-/
@[category research solved, AMS 5 52]
theorem erdos_105.variants.beck_szemeredi_trotter : ∃ c > (0 : ℝ),
    ∀ A B : Finset ℝ², Disjoint A B → (B.card : ℝ) ≤ c * A.card →
      ¬ Collinear ℝ (A : Set ℝ²) →
      ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ ∀ b ∈ B, b ∉ line[ℝ, p, q] := by
  sorry

set_option linter.style.formal_proof_palomar false in
/--
It remains possible that this holds with $n-4$ (or in general with $n-O(1)$ or $(1-o(1))n$).

This fails with $n-4$ as well: Core_65536 gives an explicit counterexample in the
[forum](https://www.erdosproblems.com/forum/thread/105#post-8033) (24 July 2026), with $|A| = 10$
and $|B| = 6$ and integer coordinates, in which every line through two points of $A$ contains a
point of $B$. The incidences have been verified in Lean.
-/
@[category research solved, question, AMS 5 52, formal_proof using lean4 at
  "https://github.com/kusasyu36/erdos105-sub-four/blob/a2d073034d2d15af216d8bd71771f1eda13b3de3/Erdos105SubFour.lean#L93"]
theorem erdos_105.variants.sub_four :
    ¬ ∀ A B : Finset ℝ², Disjoint A B → A.card = B.card + 4 →
      ¬ Collinear ℝ (A : Set ℝ²) →
      ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ ∀ b ∈ B, b ∉ line[ℝ, p, q] := by
  sorry

end Erdos105
