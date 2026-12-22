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
# Kusner's conjecture

The *equilateral dimension* of a metric space is the largest number of points that can be chosen
so that every two distinct chosen points are at the same distance. In $d$-dimensional Euclidean
space it is $d + 1$, and in $d$-dimensional space with the $L^\infty$ (Chebyshev) norm it is
$2^d$.

For $d$-dimensional space with the $L^1$ (Manhattan, or taxicab) norm, the $2d$ vertices
$\pm e_1, \dots, \pm e_d$ of the cross polytope are equidistant, so the equilateral dimension is
at least $2d$. *Kusner's conjecture* says that this is optimal: at most $2d$ points of
$\mathbb{R}^d$ can be pairwise equidistant in the $L^1$ norm. The conjecture is known for
$d \leq 7$, and the equilateral dimension is known to be $O(d \log d)$ in general.

*References:*
- [Wikipedia: Equilateral dimension](https://en.wikipedia.org/wiki/Equilateral_dimension)
- [Wikipedia: List of unsolved problems in mathematics](https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics)
- R. K. Guy, *An olla-podrida of open problems, often oddly posed*, Amer. Math. Monthly 90 (1983),
  196–200.
- J. Koolen, M. Laurent, A. Schrijver, *Equilateral dimension of the rectilinear space*,
  Des. Codes Cryptogr. 21 (2000), 149–164.
-/

@[expose] public section

open Finset

namespace KusnerConjecture

/-- The space $\mathbb{R}^d$ equipped with the $L^1$ (Manhattan) distance
$\operatorname{dist}(x, y) = \sum_i |x_i - y_i|$. -/
abbrev L1Space (d : ℕ) := PiLp 1 (fun _ : Fin d => ℝ)

/-- A finite set of points is *equilateral* if there is a positive distance $r$ such that every
two distinct points of the set are at distance $r$. -/
def IsEquilateral {d : ℕ} (S : Finset (L1Space d)) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → dist x y = r

/--
**Kusner's conjecture.** In $d$-dimensional space with the $L^1$ norm, every equilateral set has
at most $2d$ points. (The hypothesis $1 \leq d$ excludes dimension $0$, where the single
point of $\mathbb{R}^0$ is equilateral by vacuity.)
-/
@[category research open, AMS 5 46 52]
theorem kusner_conjecture (d : ℕ) (hd : 1 ≤ d) (S : Finset (L1Space d))
    (hS : IsEquilateral S) :
    S.card ≤ 2 * d := by
  sorry

/-- The vertices $\pm e_i$ of the cross polytope in $d$ dimensions, indexed by a coordinate and a
sign. -/
def crossPolytopeVertex (d : ℕ) (v : Fin d × Bool) : L1Space d :=
  WithLp.toLp 1 (fun j => if j = v.1 then (if v.2 then 1 else -1) else 0)

/-- The $2d$ vertices of the cross polytope in $d$ dimensions. -/
noncomputable def crossPolytope (d : ℕ) : Finset (L1Space d) :=
  Finset.univ.image (crossPolytopeVertex d)

/--
**Kusner's conjecture, equality form.** The equilateral dimension of $d$-dimensional $L^1$ space
is exactly $2d$.
-/
@[category research open, AMS 5 46 52]
theorem kusner_conjecture.variants.eq (d : ℕ) (hd : 1 ≤ d) :
    IsGreatest {n : ℕ | ∃ S : Finset (L1Space d), IsEquilateral S ∧ S.card = n} (2 * d) := by
  sorry

/-- The $L^1$ distance is the sum of the coordinate distances. -/
@[category API, AMS 5 46 52]
theorem dist_L1 {d : ℕ} (x y : L1Space d) : dist x y = ∑ i, |x.ofLp i - y.ofLp i| := by
  rw [PiLp.dist_eq_of_L1]
  simp [Real.dist_eq]

/-- Distinct indices give distinct cross polytope vertices. -/
@[category API, AMS 5 46 52]
theorem crossPolytopeVertex_injective (d : ℕ) : Function.Injective (crossPolytopeVertex d) := by
  rintro ⟨i, s⟩ ⟨j, t⟩ h
  have h' : ∀ k, (crossPolytopeVertex d (i, s)).ofLp k = (crossPolytopeVertex d (j, t)).ofLp k :=
    fun k => by rw [h]
  have hi := h' i
  have hj := h' j
  simp only [crossPolytopeVertex, WithLp.ofLp_toLp] at hi hj
  have hij : i = j := by
    by_contra hne
    rw [ite_eq_right hne] at hi
    cases s <;> norm_num at hi
  subst hij
  simp only [↓reduceIte] at hi
  cases s <;> cases t <;> first | rfl | norm_num at hi

/-- The cross polytope in $d$ dimensions has $2d$ vertices. -/
@[category API, AMS 5 46 52]
theorem card_crossPolytope (d : ℕ) : (crossPolytope d).card = 2 * d := by
  rw [crossPolytope, Finset.card_image_of_injective _ (crossPolytopeVertex_injective d)]
  simp [mul_comm]

/-- Any two distinct vertices of the cross polytope are at $L^1$ distance $2$. -/
@[category API, AMS 5 46 52]
theorem dist_crossPolytopeVertex {d : ℕ} {v w : Fin d × Bool} (hvw : v ≠ w) :
    dist (crossPolytopeVertex d v) (crossPolytopeVertex d w) = 2 := by
  rw [dist_L1]
  obtain ⟨i, s⟩ := v
  obtain ⟨j, t⟩ := w
  simp only [crossPolytopeVertex, WithLp.ofLp_toLp]
  by_cases hij : i = j
  · subst hij
    have hst : s ≠ t := fun h => hvw (by rw [h])
    rw [Finset.sum_eq_single i]
    · cases s <;> cases t <;> simp_all <;> norm_num
    · intro k _ hk
      simp [hk]
    · simp
  · rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
      ← Finset.sum_erase_add _ _ (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)]
    have hzero : ∑ k ∈ (Finset.univ.erase i).erase j,
        |(if k = i then (if s then (1 : ℝ) else -1) else 0) -
          (if k = j then (if t then (1 : ℝ) else -1) else 0)| = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      simp only [Finset.mem_erase] at hk
      simp [hk.1, hk.2.1]
    rw [hzero]
    simp [hij, Ne.symm hij]
    cases s <;> cases t <;> norm_num

/-- The vertices of the cross polytope form an equilateral set. -/
@[category API, AMS 5 46 52]
theorem isEquilateral_crossPolytope (d : ℕ) : IsEquilateral (crossPolytope d) := by
  refine ⟨2, by norm_num, ?_⟩
  intro x hx y hy hxy
  simp only [crossPolytope, Finset.mem_image, Finset.mem_univ, true_and] at hx hy
  obtain ⟨v, rfl⟩ := hx
  obtain ⟨w, rfl⟩ := hy
  exact dist_crossPolytopeVertex (fun h => hxy (by rw [h]))

/-- In one dimension, the two points $-1$ and $1$ are equidistant. -/
@[category test, AMS 5 46 52]
theorem isEquilateral_crossPolytope_one : IsEquilateral (crossPolytope 1) ∧
    (crossPolytope 1).card = 2 :=
  ⟨isEquilateral_crossPolytope 1, card_crossPolytope 1⟩

/-- In two dimensions, the four points $(1,0)$, $(-1,0)$, $(0,1)$, $(0,-1)$ are equilateral. -/
@[category test, AMS 5 46 52]
theorem isEquilateral_crossPolytope_two : IsEquilateral (crossPolytope 2) ∧
    (crossPolytope 2).card = 4 :=
  ⟨isEquilateral_crossPolytope 2, card_crossPolytope 2⟩

/-- The $L^1$ distance between $(1, 0)$ and $(0, -1)$ is $2$. -/
@[category test, AMS 5 46 52]
theorem dist_example :
    dist (crossPolytopeVertex 2 (0, true)) (crossPolytopeVertex 2 (1, false)) = 2 :=
  dist_crossPolytopeVertex (by decide)

/-- On the real line, three distinct points are never equilateral: the two outer points are
twice as far apart as each is from the middle point. -/
@[category test, AMS 5 46 52]
theorem not_isEquilateral_three_on_line (S : Finset (L1Space 1)) (hS : S.card = 3) :
    ¬ IsEquilateral S := by
  rintro ⟨r, hr, hdist⟩
  let f : L1Space 1 → ℝ := fun x => x.ofLp 0
  have hf : Function.Injective f := by
    intro x y h
    apply WithLp.ofLp_injective
    funext i
    fin_cases i
    exact h
  set T := S.image f with hT
  have hTcard : T.card = 3 := by rw [hT, Finset.card_image_of_injective _ hf, hS]
  have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
  have key : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → |a - b| = r := by
    intro a ha b hb hab
    rw [hT, Finset.mem_image] at ha hb
    obtain ⟨x, hx, rfl⟩ := ha
    obtain ⟨y, hy, rfl⟩ := hb
    have := hdist x hx y hy (fun h => hab (by rw [h]))
    rwa [dist_L1, Fin.sum_univ_one] at this
  set m := T.min' hTne
  set M := T.max' hTne
  have hm : m ∈ T := T.min'_mem hTne
  have hM : M ∈ T := T.max'_mem hTne
  have hmM : m ≤ M := T.min'_le _ hM
  -- the middle point
  have hrest : (T.erase m).card = 2 := by rw [Finset.card_erase_of_mem hm, hTcard]
  have hMrest : M ∈ T.erase m := by
    refine Finset.mem_erase.mpr ⟨?_, hM⟩
    intro h
    -- if m = M then T is a singleton
    have : T.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      have h1 := T.min'_le a ha
      have h2 := T.le_max' a ha
      have h3 := T.min'_le b hb
      have h4 := T.le_max' b hb
      linarith
    omega
  obtain ⟨c, hc, hcM⟩ : ∃ c ∈ T.erase m, c ≠ M := by
    by_contra hcon
    push Not at hcon
    have : (T.erase m).card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb => by rw [hcon a ha, hcon b hb]
    omega
  have hcT : c ∈ T := Finset.mem_of_mem_erase hc
  have hcm : c ≠ m := Finset.ne_of_mem_erase hc
  have hmc : m < c := lt_of_le_of_ne (T.min'_le c hcT) (Ne.symm hcm)
  have hcM' : c < M := lt_of_le_of_ne (T.le_max' c hcT) hcM
  have h1 := key m hm c hcT (Ne.symm hcm)
  have h2 := key c hcT M hM hcM
  have h3 := key m hm M hM (by intro h; rw [h] at hmc; linarith)
  rw [abs_sub_comm, abs_of_pos (by linarith)] at h1
  rw [abs_sub_comm, abs_of_pos (by linarith)] at h2
  rw [abs_sub_comm, abs_of_pos (by linarith)] at h3
  linarith

end KusnerConjecture
