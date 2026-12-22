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
# Sierksma's conjecture on the number of Tverberg partitions (1979)

Tverberg's theorem (1966) states that any $(r - 1)(d + 1) + 1$ points in $\mathbb{R}^d$ can be
partitioned into $r$ nonempty subsets whose convex hulls have a common point; such a partition is
called a *Tverberg $r$-partition*. In 1979, Gerard Sierksma conjectured (offering a Dutch cheese
as a prize) that every configuration of $(r - 1)(d + 1) + 1$ labeled points in $\mathbb{R}^d$
admits at least $((r - 1)!)^d$ unordered Tverberg $r$-partitions.

The lower bound $((r - 1)!)^d$ is sharp: it is achieved by placing $d + 1$ tight clusters of
$r - 1$ points near the vertices of a $d$-simplex together with one point at the barycenter.
The case $d = 1$ is elementary, the case $r = 2$ is Radon's theorem, and the case $d = 2, r = 3$
was proved by Hell [He08]. While asymptotically sharp exponential lower bounds have been
established [BS18], the exact bound $((r - 1)!)^d$ remains open in general.

*References:*
* [Tv66] Tverberg, H. (1966). "A generalization of Radon's theorem." *J. London Math. Soc.* 41,
  pp. 123--128.
* [Si79] Sierksma, G. (1979). "Convexity without linearity; the Dutch cheese problem."
  University of Groningen.
* [VZ93] Vućić, A. and Živaljević, R. T. (1993). "Note on a conjecture of Sierksma."
  *Discrete Comput. Geom.* 9, pp. 339--349.
* [He08] Hell, S. (2008). "Tverberg's theorem with constraints." *J. Combin. Theory Ser. A* 115,
  pp. 1402--1416.
* [BS18] Bárány, I. and Soberón, P. (2018). "Tverberg's theorem is 50 years old: a survey."
  *Bull. Amer. Math. Soc.* 55, pp. 459--492.
* [MathWorld] Weisstein, E. W. "Sierksma's Conjecture."
  [MathWorld](https://mathworld.wolfram.com/SierksmasConjecture.html)
-/

@[expose] public section

namespace SierksmaConjecture

/-- A collection `P` of subsets of `Fin N` is an unordered *Tverberg `r`-partition* of a labeled
point configuration `x : Fin N → Fin d → ℝ` if `P` partitions `Fin N` into `r` nonempty pairwise
disjoint parts whose convex hulls share a common point. -/
def IsTverbergPartition {d N : ℕ} (x : Fin N → Fin d → ℝ) (r : ℕ)
    (P : Finset (Finset (Fin N))) : Prop :=
  P.card = r ∧
  (∀ A ∈ P, A.Nonempty) ∧
  (P : Set (Finset (Fin N))).PairwiseDisjoint id ∧
  P.biUnion id = Finset.univ ∧
  ∃ p : Fin d → ℝ, ∀ A ∈ P, p ∈ convexHull ℝ (x '' (A : Set (Fin N)))

/-- The number of unordered Tverberg `r`-partitions of a labeled point configuration
`x : Fin N → Fin d → ℝ`. -/
noncomputable def tverbergPartitionCount {d N : ℕ} (x : Fin N → Fin d → ℝ) (r : ℕ) : ℕ :=
  open scoped Classical in
  (Finset.univ.filter (IsTverbergPartition x r)).card

/--
**Sierksma's conjecture (1979).**
For all integers $d \ge 1$ and $r \ge 2$, every configuration of $(r - 1)(d + 1) + 1$ labeled
points in $\mathbb{R}^d$ admits at least $((r - 1)!)^d$ unordered Tverberg $r$-partitions.
-/
@[category research open, AMS 5 52]
theorem sierksma_conjecture (d r : ℕ) (hd : 1 ≤ d) (hr : 2 ≤ r)
    (x : Fin ((r - 1) * (d + 1) + 1) → Fin d → ℝ) :
    ((r - 1).factorial) ^ d ≤ tverbergPartitionCount x r := by
  sorry

/-- For a constant configuration, every partition into `r` nonempty parts is a Tverberg
`r`-partition. -/
@[category API, AMS 5 52]
theorem isTverbergPartition_const {d N r : ℕ} (p : Fin d → ℝ)
    (P : Finset (Finset (Fin N)))
    (hcard : P.card = r) (hne : ∀ A ∈ P, A.Nonempty)
    (hdisj : (P : Set (Finset (Fin N))).PairwiseDisjoint id)
    (hunion : P.biUnion id = Finset.univ) :
    IsTverbergPartition (fun _ : Fin N => p) r P := by
  refine ⟨hcard, hne, hdisj, hunion, p, fun A hA => ?_⟩
  obtain ⟨i, hi⟩ := hne A hA
  exact subset_convexHull ℝ _ ⟨i, hi, rfl⟩

/-- **Sierksma's conjecture in dimension $d = 1$.**
For every $r \ge 2$, any configuration of $2r - 1$ labeled points on $\mathbb{R}$ admits at least
$(r - 1)!$ unordered Tverberg $r$-partitions: sort the points, place the median in its own
singleton part, and pair the $r - 1$ points on the left with the $r - 1$ points on the right via
any permutation of `Fin (r - 1)`. -/
@[category test, AMS 5 52]
theorem sierksma_conjecture_dim_one (r : ℕ) (hr : 2 ≤ r)
    (x : Fin ((r - 1) * (1 + 1) + 1) → Fin 1 → ℝ) :
    ((r - 1).factorial) ^ 1 ≤ tverbergPartitionCount x r := by
  classical
  let m := r - 1
  let f : Fin ((r - 1) * (1 + 1) + 1) → ℝ := fun i => x i 0
  let σ : Equiv.Perm (Fin ((r - 1) * (1 + 1) + 1)) := Tuple.sort f
  have hmono : Monotone (f ∘ σ) := Tuple.monotone_sort f
  let midIdx : Fin ((r - 1) * (1 + 1) + 1) := ⟨m, by omega⟩
  let leftIdx (i : Fin m) : Fin ((r - 1) * (1 + 1) + 1) := ⟨i.1, by omega⟩
  let rightIdx (j : Fin m) : Fin ((r - 1) * (1 + 1) + 1) := ⟨m + 1 + j.1, by omega⟩
  let mkPart (τ : Equiv.Perm (Fin m)) : Finset (Finset (Fin ((r - 1) * (1 + 1) + 1))) :=
    insert {σ midIdx}
      (Finset.univ.image fun i : Fin m => ({σ (leftIdx i), σ (rightIdx (τ i))} : Finset _))
  have hmem_Tverberg : ∀ τ : Equiv.Perm (Fin m), IsTverbergPartition x r (mkPart τ) := by
    intro τ
    have hmid_ne_left : ∀ i : Fin m, σ midIdx ≠ σ (leftIdx i) := fun i h => by
      have := σ.injective h; simp [midIdx, leftIdx] at this; omega
    have hmid_ne_right : ∀ j : Fin m, σ midIdx ≠ σ (rightIdx j) := fun j h => by
      have := σ.injective h; simp [midIdx, rightIdx] at this; omega
    have hleft_ne_right : ∀ i j : Fin m, σ (leftIdx i) ≠ σ (rightIdx j) := fun i j h => by
      have := σ.injective h; simp [leftIdx, rightIdx] at this; omega
    have hleft_inj : Function.Injective (fun i : Fin m => σ (leftIdx i)) := fun i₁ i₂ h => by
      have := σ.injective h; simp [leftIdx] at this; exact Fin.ext this
    have hright_inj : Function.Injective (fun j : Fin m => σ (rightIdx j)) := fun j₁ j₂ h => by
      have := σ.injective h; simp [rightIdx] at this; exact Fin.ext (by omega)
    have himg_inj : Function.Injective
        (fun i : Fin m => ({σ (leftIdx i), σ (rightIdx (τ i))} : Finset _)) := by
      intro i₁ i₂ h
      dsimp only at h
      have hmem : σ (leftIdx i₁) ∈ ({σ (leftIdx i₂), σ (rightIdx (τ i₂))} : Finset _) := by
        rw [← h]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h1 | h2
      · exact hleft_inj h1
      · exact absurd h2 (hleft_ne_right i₁ (τ i₂))
    have hmid_not_in_img : {σ midIdx} ∉
        Finset.univ.image (fun i : Fin m => ({σ (leftIdx i), σ (rightIdx (τ i))} : Finset _)) := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      intro i hi
      have hmem : σ (leftIdx i) ∈ ({σ midIdx} : Finset _) := by rw [← hi]; simp
      simp only [Finset.mem_singleton] at hmem
      exact hmid_ne_left i hmem.symm
    refine ⟨?_, ?_, ?_, ?_, x (σ midIdx), ?_⟩
    · rw [Finset.card_insert_of_notMem hmid_not_in_img,
        Finset.card_image_of_injective _ himg_inj, Finset.card_univ, Fintype.card_fin]
      omega
    · intro A hA
      simp only [mkPart, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hA
      rcases hA with rfl | ⟨i, rfl⟩
      · exact Finset.singleton_nonempty _
      · exact Finset.insert_nonempty _ _
    · intro A hA B hB hAB
      simp only [mkPart, Finset.mem_coe, Finset.mem_insert, Finset.mem_image,
        Finset.mem_univ, true_and] at hA hB
      rcases hA with rfl | ⟨i₁, rfl⟩ <;> rcases hB with rfl | ⟨i₂, rfl⟩
      · exact absurd rfl hAB
      · change Disjoint ({σ midIdx} : Finset _) {σ (leftIdx i₂), σ (rightIdx (τ i₂))}
        simp [hmid_ne_left i₂, hmid_ne_right (τ i₂)]
      · change Disjoint ({σ (leftIdx i₁), σ (rightIdx (τ i₁))} : Finset _) {σ midIdx}
        simp [hmid_ne_left i₁, hmid_ne_right (τ i₁)]
      · have hi : i₁ ≠ i₂ := fun h => hAB (by subst h; rfl)
        change Disjoint ({σ (leftIdx i₁), σ (rightIdx (τ i₁))} : Finset _)
          {σ (leftIdx i₂), σ (rightIdx (τ i₂))}
        simp only [Finset.disjoint_left, Finset.mem_insert, Finset.mem_singleton]
        intro u hu
        rcases hu with rfl | rfl
        · rintro (h1 | h2)
          · exact hi (hleft_inj h1)
          · exact hleft_ne_right i₁ (τ i₂) h2
        · rintro (h1 | h2)
          · exact hleft_ne_right i₂ (τ i₁) h1.symm
          · exact hi (τ.injective (hright_inj h2))
    · ext u
      simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
      let k := σ.symm u
      have huk : σ k = u := σ.apply_symm_apply u
      by_cases hk_lt : k.1 < m
      · refine ⟨{σ (leftIdx ⟨k.1, hk_lt⟩), σ (rightIdx (τ ⟨k.1, hk_lt⟩))}, ?_, ?_⟩
        · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _))
        · simp [leftIdx, ← huk]
      · by_cases hk_eq : k.1 = m
        · refine ⟨{σ midIdx}, Finset.mem_insert_self _ _, ?_⟩
          have : k = midIdx := Fin.ext hk_eq
          simp [← huk, this]
        · have hk_gt : m + 1 ≤ k.1 := by omega
          have hj_lt : k.1 - (m + 1) < m := by omega
          let j : Fin m := ⟨k.1 - (m + 1), hj_lt⟩
          let i : Fin m := τ.symm j
          refine ⟨{σ (leftIdx i), σ (rightIdx (τ i))}, ?_, ?_⟩
          · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _))
          · have hri : rightIdx (τ i) = k := by
              apply Fin.ext
              simp only [rightIdx, i, Equiv.apply_symm_apply, j]
              omega
            simp [hri, huk]
    · intro A hA
      simp only [mkPart, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hA
      rcases hA with rfl | ⟨i, rfl⟩
      · exact subset_convexHull ℝ _ ⟨σ midIdx, Finset.mem_singleton_self _, rfl⟩
      · have hle1 : f (σ (leftIdx i)) ≤ f (σ midIdx) :=
          hmono (show leftIdx i ≤ midIdx by simp [Fin.le_def, leftIdx, midIdx])
        have hle2 : f (σ midIdx) ≤ f (σ (rightIdx (τ i))) :=
          hmono (show midIdx ≤ rightIdx (τ i) by simp [Fin.le_def, midIdx, rightIdx]; omega)
        set a := f (σ (leftIdx i))
        set b := f (σ midIdx)
        set c := f (σ (rightIdx (τ i)))
        have hmem_l : x (σ (leftIdx i)) ∈
            convexHull ℝ (x '' (({σ (leftIdx i), σ (rightIdx (τ i))} : Finset _) : Set _)) :=
          subset_convexHull ℝ _ ⟨σ (leftIdx i), by simp, rfl⟩
        have hmem_r : x (σ (rightIdx (τ i))) ∈
            convexHull ℝ (x '' (({σ (leftIdx i), σ (rightIdx (τ i))} : Finset _) : Set _)) :=
          subset_convexHull ℝ _ ⟨σ (rightIdx (τ i)), by simp, rfl⟩
        by_cases hac : a = c
        · have hab : b = a := le_antisymm (hac ▸ hle2) hle1
          have hx : x (σ midIdx) = x (σ (leftIdx i)) := by
            ext k; fin_cases k; exact hab
          rw [hx]; exact hmem_l
        · have hlt : 0 < c - a := sub_pos.mpr (lt_of_le_of_ne (le_trans hle1 hle2) hac)
          set t := (c - b) / (c - a)
          have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hle2) hlt.le
          have hs0 : 0 ≤ 1 - t := by
            rw [sub_nonneg, div_le_one hlt]; linarith
          have hcomb :
              t • x (σ (leftIdx i)) + (1 - t) • x (σ (rightIdx (τ i))) = x (σ midIdx) := by
            ext k; fin_cases k
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, t]
            have hne : c - a ≠ 0 := ne_of_gt hlt
            change (c - b) / (c - a) * a + (1 - (c - b) / (c - a)) * c = b
            field_simp [hne]
            ring
          rw [← hcomb]
          exact (convex_convexHull ℝ _) hmem_l hmem_r ht0 hs0 (add_sub_cancel t 1)
  have hmk_inj : Function.Injective mkPart := by
    intro τ₁ τ₂ h
    ext i
    have hmem : ({σ (leftIdx i), σ (rightIdx (τ₁ i))} : Finset _) ∈ mkPart τ₂ := by
      rw [← h]
      exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    simp only [mkPart, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hmem
    rcases hmem with hsing | ⟨i', hi'⟩
    · have h1 : σ (leftIdx i) ∈ ({σ midIdx} : Finset _) := by rw [← hsing]; simp
      simp only [Finset.mem_singleton] at h1
      have := σ.injective h1; simp [leftIdx, midIdx] at this; omega
    · have h1 : σ (leftIdx i) ∈ ({σ (leftIdx i'), σ (rightIdx (τ₂ i'))} : Finset _) := by
        rw [hi']; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1
      have hii' : i = i' := by
        rcases h1 with hl | hr'
        · have := σ.injective hl; simp [leftIdx] at this; exact Fin.ext this
        · have := σ.injective hr'; simp [leftIdx, rightIdx] at this; omega
      subst hii'
      have h2 : σ (rightIdx (τ₁ i)) ∈ ({σ (leftIdx i), σ (rightIdx (τ₂ i))} : Finset _) := by
        rw [hi']; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at h2
      rcases h2 with hl | hr'
      · have := σ.injective hl; simp [leftIdx, rightIdx] at this; omega
      · have := σ.injective hr'; simp [rightIdx] at this; omega
  rw [pow_one, tverbergPartitionCount]
  calc
    m.factorial = Fintype.card (Equiv.Perm (Fin m)) := by rw [Fintype.card_perm, Fintype.card_fin]
    _ = (Finset.univ.image mkPart).card := by
      rw [Finset.card_image_of_injective _ hmk_inj, Finset.card_univ]
    _ ≤ (Finset.univ.filter (IsTverbergPartition x r)).card := by
      apply Finset.card_le_card
      intro P hP
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hP
      obtain ⟨τ, rfl⟩ := hP
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem_Tverberg τ⟩

/-- Sharpness sanity check for $d = 1, r = 2$: the configuration $(0, 1, 2)$ on $\mathbb{R}$ has
exactly one Tverberg $2$-partition, matching $((2 - 1)!)^1 = 1$. -/
@[category test, AMS 5 52]
theorem sierksma_sharp_d1_r2 :
    tverbergPartitionCount (fun i : Fin 3 => (fun _ : Fin 1 => (i.1 : ℝ))) 2 = 1 := by
  classical
  set x : Fin 3 → Fin 1 → ℝ := fun i _ => (i.1 : ℝ)
  apply le_antisymm
  · have hsub : Finset.univ.filter (IsTverbergPartition x 2) ⊆
        ({({{(1 : Fin 3)}, {(0 : Fin 3), (2 : Fin 3)}} : Finset (Finset (Fin 3)))} :
          Finset (Finset (Finset (Fin 3)))) := by
      intro P hP
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP
      obtain ⟨hcard, hne, hdisj, hunion, p, hp⟩ := hP
      rw [Finset.card_eq_two] at hcard
      obtain ⟨A, B, hAB, rfl⟩ := hcard
      have hneA : A.Nonempty := hne A (by simp)
      have hneB : B.Nonempty := hne B (by simp)
      have hdisjAB : Disjoint A B := hdisj (by simp) (by simp) hAB
      have hunionAB : A ∪ B = Finset.univ := by simpa using hunion
      have hcardAB : A.card + B.card = 3 := by
        rw [← Finset.card_union_of_disjoint hdisjAB, hunionAB]; decide
      have hle_of_hull : ∀ (S : Finset (Fin 3)) (c : ℝ),
          (∀ i ∈ S, (i.1 : ℝ) ≤ c) → p ∈ convexHull ℝ (x '' (S : Set (Fin 3))) → p 0 ≤ c := by
        intro S c hS hpS
        have hconv : Convex ℝ {q : Fin 1 → ℝ | q 0 ≤ c} := by
          intro q₁ hq₁ q₂ hq₂ a b ha hb hab
          simp only [Set.mem_ofPred_eq] at hq₁ hq₂ ⊢
          change a * q₁ 0 + b * q₂ 0 ≤ c
          have h1 : a * q₁ 0 ≤ a * c := mul_le_mul_of_nonneg_left hq₁ ha
          have h2 : b * q₂ 0 ≤ b * c := mul_le_mul_of_nonneg_left hq₂ hb
          have h3 : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
          linarith
        have hsub' : x '' (S : Set (Fin 3)) ⊆ {q : Fin 1 → ℝ | q 0 ≤ c} := by
          rintro _ ⟨i, hi, rfl⟩; exact hS i hi
        exact convexHull_min hsub' hconv hpS
      have hge_of_hull : ∀ (S : Finset (Fin 3)) (c : ℝ),
          (∀ i ∈ S, c ≤ (i.1 : ℝ)) → p ∈ convexHull ℝ (x '' (S : Set (Fin 3))) → c ≤ p 0 := by
        intro S c hS hpS
        have hconv : Convex ℝ {q : Fin 1 → ℝ | c ≤ q 0} := by
          intro q₁ hq₁ q₂ hq₂ a b ha hb hab
          simp only [Set.mem_ofPred_eq] at hq₁ hq₂ ⊢
          change c ≤ a * q₁ 0 + b * q₂ 0
          have h1 : a * c ≤ a * q₁ 0 := mul_le_mul_of_nonneg_left hq₁ ha
          have h2 : b * c ≤ b * q₂ 0 := mul_le_mul_of_nonneg_left hq₂ hb
          have h3 : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
          linarith
        have hsub' : x '' (S : Set (Fin 3)) ⊆ {q : Fin 1 → ℝ | c ≤ q 0} := by
          rintro _ ⟨i, hi, rfl⟩; exact hS i hi
        exact convexHull_min hsub' hconv hpS
      have hpA := hp A (by simp)
      have hpB := hp B (by simp)
      have hnot0 : A ≠ {0} := by
        rintro rfl
        have hB : B = {1, 2} := by
          ext i; have := Finset.mem_univ i; rw [← hunionAB, Finset.mem_union] at this
          fin_cases i
          · simp [Finset.disjoint_left.mp hdisjAB]
          · simp at this ⊢; exact this
          · simp at this ⊢; exact this
        subst hB
        have h1 : p 0 ≤ 0 := hle_of_hull {0} 0 (by simp) hpA
        have h2 : 1 ≤ p 0 := hge_of_hull {1, 2} 1 (by simp) hpB
        linarith
      have hnot2 : A ≠ {2} := by
        rintro rfl
        have hB : B = {0, 1} := by
          ext i; have := Finset.mem_univ i; rw [← hunionAB, Finset.mem_union] at this
          fin_cases i
          · simp at this ⊢; exact this
          · simp at this ⊢; exact this
          · simp [Finset.disjoint_left.mp hdisjAB]
        subst hB
        have h1 : 2 ≤ p 0 := hge_of_hull {2} 2 (by simp) hpA
        have h2 : p 0 ≤ 1 := hle_of_hull {0, 1} 1 (by simp) hpB
        linarith
      have hBnot0 : B ≠ {0} := by
        rintro rfl
        have hA : A = {1, 2} := by
          ext i; have := Finset.mem_univ i; rw [← hunionAB, Finset.mem_union] at this
          fin_cases i
          · simp [Finset.disjoint_right.mp hdisjAB]
          · simp at this ⊢; exact this
          · simp at this ⊢; exact this
        subst hA
        have h1 : p 0 ≤ 0 := hle_of_hull {0} 0 (by simp) hpB
        have h2 : 1 ≤ p 0 := hge_of_hull {1, 2} 1 (by simp) hpA
        linarith
      have hBnot2 : B ≠ {2} := by
        rintro rfl
        have hA : A = {0, 1} := by
          ext i; have := Finset.mem_univ i; rw [← hunionAB, Finset.mem_union] at this
          fin_cases i
          · simp at this ⊢; exact this
          · simp at this ⊢; exact this
          · simp [Finset.disjoint_right.mp hdisjAB]
        subst hA
        have h1 : 2 ≤ p 0 := hge_of_hull {2} 2 (by simp) hpB
        have h2 : p 0 ≤ 1 := hle_of_hull {0, 1} 1 (by simp) hpA
        linarith
      have hAcard : A.card = 1 ∨ B.card = 1 := by
        have := hneA.card_pos; have := hneB.card_pos; omega
      simp only [Finset.mem_singleton]
      rcases hAcard with hA1 | hB1
      · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hA1
        have ha1 : a = 1 := by fin_cases a <;> tauto
        subst ha1
        have hB : B = {0, 2} := by
          ext i; have := Finset.mem_univ i; rw [← hunionAB, Finset.mem_union] at this
          fin_cases i
          · simp at this ⊢; exact this
          · simp [Finset.disjoint_left.mp hdisjAB]
          · simp at this ⊢; exact this
        subst hB; rfl
      · obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp hB1
        have hb1 : b = 1 := by fin_cases b <;> tauto
        subst hb1
        have hA : A = {0, 2} := by
          ext i; have := Finset.mem_univ i; rw [← hunionAB, Finset.mem_union] at this
          fin_cases i
          · simp at this ⊢; exact this
          · simp [Finset.disjoint_right.mp hdisjAB]
          · simp at this ⊢; exact this
        subst hA
        exact Finset.pair_comm _ _
    exact (Finset.card_le_card hsub).trans (by simp)
  · simpa using sierksma_conjecture_dim_one 2 (by omega) x

end SierksmaConjecture
