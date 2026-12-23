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
# The Tverberg–Vrećica conjecture

Let $0 \le k \le d - 1$ and let $r_0, \dots, r_k$ be positive integers. Given $k + 1$ finite
sets $S_i \subset \mathbb{R}^d$ with $|S_i| = (r_i - 1)(d - k + 1) + 1$, the conjecture asserts
that each $S_i$ can be partitioned into $r_i$ parts so that a single $k$-flat meets the convex
hull of every part.

The case $k = 0$ is Tverberg's theorem. If every $r_i = 1$, any $k + 1$ points lie on a
$k$-flat. Tverberg and Vrećica proved the case $k = d - 1$. Karasev proved the conjecture when
every $r_i$ is a power of the same prime $p$ and $p(d - k)$ is even. Sadovek and Soberón proved
a complex analogue. The real conjecture remains open in general.

*References:*
* H. Tverberg and S. Vrećica, *On generalizations of Radon's theorem and the ham sandwich
  theorem*, European J. Combin. **14** (1993), 259–264.
* H. Tverberg, *A generalization of Radon's theorem*, J. London Math. Soc. **41** (1966),
  123–128.
* R. N. Karasev, *Tverberg's transversal conjecture and analogues of nonembeddability theorems
  for transversals*, Discrete Comput. Geom. **38** (2007), 513–525.
* N. Sadovek and P. Soberón, *Complex analogues of the Tverberg–Vrećica conjecture and central
  transversal theorems*, [arXiv:2408.14337](https://arxiv.org/abs/2408.14337).
-/

@[expose] public section

open Finset Module

namespace TverbergVrecicaConjecture

/-- The Tverberg–Vrećica number of points in dimension `d` for a `k`-flat and `r` parts. -/
@[category API, AMS 52]
def tverbergVrecicaCard (d k r : ℕ) : ℕ :=
  (r - 1) * (d - k + 1) + 1

/-- `P` partitions `S` into `r` nonempty blocks. -/
@[category API, AMS 52]
def IsPartitionInto {d r : ℕ} (S : Finset (EuclideanSpace ℝ (Fin d)))
    (P : Fin r → Finset (EuclideanSpace ℝ (Fin d))) : Prop :=
  (∀ j, P j ⊆ S) ∧ (∀ j, (P j).Nonempty) ∧
    (∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (P j₁) (P j₂)) ∧ S = univ.biUnion P

/-- A `k`-flat meets the convex hull of every block of every partition. -/
@[category API, AMS 52]
def IsCommonTransversal {d k : ℕ} {r : Fin (k + 1) → ℕ}
    (P : (i : Fin (k + 1)) → Fin (r i) → Finset (EuclideanSpace ℝ (Fin d)))
    (V : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ i j, ((V : Set (EuclideanSpace ℝ (Fin d))) ∩
    convexHull ℝ (P i j : Set (EuclideanSpace ℝ (Fin d)))).Nonempty

/--
**The Tverberg–Vrećica conjecture (1993).**

Let $0 \le k \le d - 1$ and let $r_i \ge 1$. If $S_i \subset \mathbb{R}^d$ has
$(r_i - 1)(d - k + 1) + 1$ points, then each $S_i$ has a partition into $r_i$ parts whose convex
hulls are all met by one $k$-dimensional affine subspace.
-/
@[category research open, AMS 52]
theorem tverberg_vrecica_conjecture {d k : ℕ} (hd : 1 ≤ d) (hk : k + 1 ≤ d)
    (r : Fin (k + 1) → ℕ) (hr : ∀ i, 1 ≤ r i)
    (S : Fin (k + 1) → Finset (EuclideanSpace ℝ (Fin d)))
    (hS : ∀ i, (S i).card = tverbergVrecicaCard d k (r i)) :
    ∃ (P : (i : Fin (k + 1)) → Fin (r i) → Finset (EuclideanSpace ℝ (Fin d)))
      (V : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))),
      (∀ i, IsPartitionInto (S i) (P i)) ∧
        (V : Set (EuclideanSpace ℝ (Fin d))).Nonempty ∧
          finrank ℝ V.direction = k ∧ IsCommonTransversal P V := by
  sorry

/-- A subspace of dimension at most `n` extends to a subspace of dimension `n`, provided the
ambient space has dimension at least `n`. -/
@[category API, AMS 52]
lemma exists_submodule_le_finrank_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (W : Submodule ℝ E) {n : ℕ}
    (hW : finrank ℝ W ≤ n) (hn : n ≤ finrank ℝ E) :
    ∃ U : Submodule ℝ E, W ≤ U ∧ finrank ℝ U = n := by
  induction hdiff : n - finrank ℝ W generalizing W with
  | zero =>
    exact ⟨W, le_rfl, by omega⟩
  | succ m ih =>
    have hlt : finrank ℝ W < finrank ℝ E := by omega
    have hne : W ≠ ⊤ := by
      intro htop
      have : finrank ℝ W = finrank ℝ E := by rw [htop, finrank_top]
      omega
    have hnot : ∃ v : E, v ∉ W := by
      by_contra h
      push Not at h
      exact hne (eq_top_iff.mpr fun v _ => h v)
    obtain ⟨v, hv⟩ := hnot
    let W' : Submodule ℝ E := W ⊔ Submodule.span ℝ {v}
    have hW' : finrank ℝ W' = finrank ℝ W + 1 := by
      have hsum := Submodule.finrank_sup_add_finrank_inf_eq W (Submodule.span ℝ {v})
      have hv0 : v ≠ 0 := fun h => hv (h ▸ W.zero_mem)
      have hinf : W ⊓ Submodule.span ℝ {v} = ⊥ := by
        refine eq_bot_iff.mpr ?_
        intro x hx
        obtain ⟨hxW, hxspan⟩ := Submodule.mem_inf.mp hx
        obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hxspan
        by_cases ha0 : a = 0
        · simp [← ha, ha0]
        · exact (hv (by
            have : v = a⁻¹ • x := by
              rw [← ha, inv_smul_smul₀ ha0]
            rw [this]
            exact W.smul_mem _ hxW)).elim
      rw [hinf, finrank_bot, add_zero, finrank_span_singleton hv0] at hsum
      exact hsum
    have hle : W ≤ W' := le_sup_left
    have hW'le : finrank ℝ W' ≤ n := by omega
    have hdiff' : n - finrank ℝ W' = m := by omega
    obtain ⟨U, hUle, hU⟩ := ih W' hW'le hdiff'
    exact ⟨U, hle.trans hUle, hU⟩

/-- Any `k + 1` points of `ℝ^d`, with `k < d`, lie on a common `k`-flat. -/
@[category API, AMS 52]
lemma exists_kFlat_through_points {d k : ℕ} (hk : k + 1 ≤ d)
    (p : Fin (k + 1) → EuclideanSpace ℝ (Fin d)) :
    ∃ V : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
      (V : Set (EuclideanSpace ℝ (Fin d))).Nonempty ∧ finrank ℝ V.direction = k ∧
        ∀ i, p i ∈ V := by
  let A := affineSpan ℝ (Set.range p)
  have hA : finrank ℝ A.direction ≤ k := by
    have hcard : Fintype.card (Fin (k + 1)) = k + 1 := Fintype.card_fin _
    rw [direction_affineSpan]
    exact finrank_vectorSpan_range_le (k := ℝ) (V := EuclideanSpace ℝ (Fin d))
      (P := EuclideanSpace ℝ (Fin d)) p hcard
  have hkE : k ≤ finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
    simpa [finrank_euclideanSpace_fin] using Nat.le_of_succ_le hk
  obtain ⟨U, hUle, hU⟩ := exists_submodule_le_finrank_eq A.direction hA hkE
  let V := AffineSubspace.mk' (p 0) U
  refine ⟨V, AffineSubspace.mk'_nonempty _ _, ?_, ?_⟩
  · rw [AffineSubspace.direction_mk']
    exact hU
  · intro i
    have hi : p i ∈ A := mem_affineSpan ℝ (Set.mem_range_self i)
    have h0 : p 0 ∈ A := mem_affineSpan ℝ (Set.mem_range_self 0)
    have hdir : p i -ᵥ p 0 ∈ A.direction :=
      AffineSubspace.vsub_mem_direction hi h0
    exact (AffineSubspace.mem_mk' (p := p 0) (q := p i)).2 (hUle hdir)

/-- If every `r_i = 1`, the Tverberg–Vrećica conclusion holds: the unique block of each
singleton meets a common `k`-flat. -/
@[category test, AMS 52]
theorem tverberg_vrecica_of_forall_r_eq_one {d k : ℕ} (hk : k + 1 ≤ d)
    (S : Fin (k + 1) → Finset (EuclideanSpace ℝ (Fin d)))
    (hS : ∀ i, (S i).card = 1) :
    ∃ (P : (i : Fin (k + 1)) → Fin 1 → Finset (EuclideanSpace ℝ (Fin d)))
      (V : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))),
      (∀ i, IsPartitionInto (S i) (P i)) ∧
        (V : Set (EuclideanSpace ℝ (Fin d))).Nonempty ∧
          finrank ℝ V.direction = k ∧ IsCommonTransversal (r := fun _ => 1) P V := by
  choose p hp using fun i => card_eq_one.mp (hS i)
  obtain ⟨V, hVne, hVdim, hpV⟩ := exists_kFlat_through_points hk p
  refine ⟨fun i _ => S i, V, ?_, hVne, hVdim, ?_⟩
  · intro i
    refine ⟨fun _ => Subset.rfl, fun _ => ?_, ?_, ?_⟩
    · exact card_pos.mp (by simp [hS i])
    · intro j₁ j₂ hne
      exact (hne (Subsingleton.elim j₁ j₂)).elim
    · ext x
      simp
  · intro i j
    have hpi : p i ∈ S i := by
      simp [hp i]
    refine ⟨p i, hpV i, ?_⟩
    exact subset_convexHull ℝ _ hpi

/-- The one-point case of Tverberg's theorem: a single point is a `0`-flat meeting its own
convex hull. -/
@[category test, AMS 52]
theorem tverberg_vrecica_zero_one {d : ℕ} (_hd : 1 ≤ d)
    (S : Finset (EuclideanSpace ℝ (Fin d))) (hS : S.card = 1) :
    ∃ (P : Fin 1 → Finset (EuclideanSpace ℝ (Fin d)))
      (V : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))),
      IsPartitionInto S P ∧ (V : Set (EuclideanSpace ℝ (Fin d))).Nonempty ∧
        finrank ℝ V.direction = 0 ∧
          ∀ j, ((V : Set (EuclideanSpace ℝ (Fin d))) ∩
            convexHull ℝ (P j : Set (EuclideanSpace ℝ (Fin d)))).Nonempty := by
  obtain ⟨p, hp⟩ := card_eq_one.mp hS
  let V := AffineSubspace.mk' p (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
  refine ⟨fun _ => S, V, ?_, AffineSubspace.mk'_nonempty _ _, ?_, ?_⟩
  · refine ⟨fun _ => Subset.rfl, fun _ => ⟨p, by simp [hp]⟩, ?_, ?_⟩
    · intro j₁ j₂ hne
      exact (hne (Subsingleton.elim j₁ j₂)).elim
    · ext x
      simp
  · simp [V, AffineSubspace.direction_mk']
  · intro j
    refine ⟨p, ?_, ?_⟩
    · exact AffineSubspace.self_mem_mk' _ _
    · exact subset_convexHull ℝ _ (by simp [hp])

/-- On the line, a point whose coordinate lies between two others belongs to their segment. -/
@[category API, AMS 52]
lemma mem_segment_of_coord_between {a b x : EuclideanSpace ℝ (Fin 1)}
    (h₁ : a 0 ≤ x 0) (h₂ : x 0 ≤ b 0) :
    x ∈ segment ℝ a b := by
  by_cases hab : a 0 = b 0
  · have hx : x 0 = a 0 := le_antisymm (h₂.trans_eq hab.symm) h₁
    have hxa : x = a := by
      ext i
      fin_cases i
      exact hx
    simpa [hxa] using left_mem_segment ℝ a b
  · have hlt : a 0 < b 0 := lt_of_le_of_ne (h₁.trans h₂) hab
    let t := (x 0 - a 0) / (b 0 - a 0)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr hlt.le)
    have ht1 : t ≤ 1 := (div_le_one (sub_pos.mpr hlt)).mpr (sub_le_sub_right h₂ _)
    have hx : x = (1 - t) • a + t • b := by
      ext i
      fin_cases i
      simp [t]
      field_simp [sub_ne_zero.mpr hlt.ne']
      ring
    rw [segment_eq_image]
    exact ⟨t, ⟨ht0, ht1⟩, hx.symm⟩

/-- Radon's theorem on the line: any three points split into two parts whose convex hulls
meet. This is the case `d = 1`, `k = 0`, `r = 2` of Tverberg–Vrećica. -/
@[category test, AMS 52]
theorem radon_real_line (S : Finset (EuclideanSpace ℝ (Fin 1))) (hS : S.card = 3) :
    ∃ (P : Fin 2 → Finset (EuclideanSpace ℝ (Fin 1)))
      (V : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 1))),
      IsPartitionInto S P ∧ (V : Set (EuclideanSpace ℝ (Fin 1))).Nonempty ∧
        finrank ℝ V.direction = 0 ∧
          ∀ j, ((V : Set (EuclideanSpace ℝ (Fin 1))) ∩
            convexHull ℝ (P j : Set (EuclideanSpace ℝ (Fin 1)))).Nonempty := by
  have hne : S.Nonempty := card_pos.mp (by omega)
  obtain ⟨lo, hlo, hmin⟩ := S.exists_min_image (fun p => p 0) hne
  obtain ⟨hi, hhi, hmax⟩ := S.exists_max_image (fun p => p 0) hne
  have hlohi : lo ≠ hi := by
    intro h
    have hconst : ∀ p ∈ S, p 0 = lo 0 := fun p hp =>
      le_antisymm (h ▸ hmax p hp) (hmin p hp)
    have hcard : S.card ≤ 1 := by
      refine card_le_one.mpr ?_
      intro p hp q hq
      ext i
      fin_cases i
      exact (hconst p hp).trans (hconst q hq).symm
    omega
  let T := S \ {lo, hi}
  have hTcard : T.card = 1 := by
    have hpair : ({lo, hi} : Finset (EuclideanSpace ℝ (Fin 1))).card = 2 := by
      simp [hlohi]
    have hsub : ({lo, hi} : Finset (EuclideanSpace ℝ (Fin 1))) ⊆ S := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hlo
      · exact hhi
    rw [card_sdiff_of_subset hsub, hS, hpair]
  obtain ⟨mid, hmid⟩ := card_eq_one.mp hTcard
  have hmidS : mid ∈ S := by
    have : mid ∈ T := by simp [hmid]
    exact (mem_sdiff.mp this).1
  have hmid_ne_lo : mid ≠ lo := by
    have : mid ∈ T := by simp [hmid]
    exact fun h => (mem_sdiff.mp this).2 (by simp [h])
  have hmid_ne_hi : mid ≠ hi := by
    have : mid ∈ T := by simp [hmid]
    exact fun h => (mem_sdiff.mp this).2 (by simp [h])
  have hseg : mid ∈ segment ℝ lo hi :=
    mem_segment_of_coord_between (hmin mid hmidS) (hmax mid hmidS)
  let P : Fin 2 → Finset (EuclideanSpace ℝ (Fin 1)) :=
    fun j => if j = 0 then {lo, hi} else {mid}
  let V := AffineSubspace.mk' mid (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin 1)))
  refine ⟨P, V, ?_, AffineSubspace.mk'_nonempty _ _, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro j
      fin_cases j
      · intro x hx
        simp [P] at hx
        rcases hx with rfl | rfl
        · exact hlo
        · exact hhi
      · intro x hx
        simp [P] at hx
        simpa [hx] using hmidS
    · intro j
      fin_cases j <;> simp [P]
    · intro j₁ j₂ hne
      fin_cases j₁ <;> fin_cases j₂
      · exact (hne rfl).elim
      · simp [P, hmid_ne_lo, hmid_ne_hi]
      · simp [P, hmid_ne_lo, hmid_ne_hi]
      · exact (hne rfl).elim
    · ext x
      constructor
      · intro hx
        by_cases hxlo : x = lo
        · simp [P, hxlo]
        · by_cases hxhi : x = hi
          · simp [P, hxhi]
          · have : x ∈ T := mem_sdiff.mpr ⟨hx, by simp [hxlo, hxhi]⟩
            have : x = mid := by simpa [hmid] using this
            simp [P, this]
      · intro hx
        simp only [mem_biUnion, mem_univ, true_and] at hx
        obtain ⟨j, hj⟩ := hx
        fin_cases j
        · simp [P] at hj
          rcases hj with rfl | rfl
          · exact hlo
          · exact hhi
        · simp [P] at hj
          simpa [hj] using hmidS
  · simp [V, AffineSubspace.direction_mk']
  · intro j
    fin_cases j
    · refine ⟨mid, AffineSubspace.self_mem_mk' _ _, ?_⟩
      have : mid ∈ convexHull ℝ ({lo, hi} : Set (EuclideanSpace ℝ (Fin 1))) :=
        segment_subset_convexHull (by simp) (by simp) hseg
      simpa [P] using this
    · refine ⟨mid, AffineSubspace.self_mem_mk' _ _, ?_⟩
      simp [P]

end TverbergVrecicaConjecture
