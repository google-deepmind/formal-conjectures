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
# Erdős Problem 132

*References:*
- [erdosproblems.com/132](https://www.erdosproblems.com/132)
- [CDL25] F. Clemen, A. Dumitrescu, and D. Liu, On multiplicities of interpoint distances. arXiv:2505.04283 (2025).
- [Er84c] Erdős, Paul, Some old and new problems in combinatorial geometry. Convexity and graph theory (Jerusalem, 1981) (1984), 129-136.
- [Er97e] Erdős, Paul, Some of my favourite unsolved problems. Math. Japon. (1997), 527-537.
- [ErFi95] Erdős, Paul and Fishburn, Peter C., Multiplicities of interpoint distances in finite planar sets. Discrete Appl. Math. (1995), 141--147.
- [HoPa34] Hopf, H. and Pannwitz, E., Aufgabe 167. Jber. Deutsch. Math. Verein. (1934), 114.
-/

@[expose] public section

open Filter EuclideanGeometry
open scoped EuclideanGeometry

namespace Erdos132

/--
The number of **unordered pairs** of distinct points of `P` at distance exactly $d$.
-/
noncomputable def distanceMultiplicity (P : Finset ℝ²) (d : ℝ) : ℕ :=
  (P.offDiag.filter fun p => dist p.1 p.2 = d).card / 2

/--
The set of distances that occur in `P` at least once but between at most $|P|$ pairs of points.
-/
noncomputable def lowMultiplicityDistances (P : Finset ℝ²) : Set ℝ :=
  {d | 0 < distanceMultiplicity P d ∧ distanceMultiplicity P d ≤ P.card}

/--
The minimum, over all configurations of $n$ points in the plane, of the number of distances that
occur at least once but between at most $n$ pairs of points.
-/
noncomputable def minLowMultiplicityDistances (n : ℕ) : ℕ :=
  sInf {(lowMultiplicityDistances P).ncard | (P : Finset ℝ²) (_ : P.card = n)}

/--
Let $A\subset \mathbb{R}^2$ be a set of $n$ points. Must there be two distances which occur at
least once but between at most $n$ pairs of points?

Note: we restrict to $n \geq 5$ following [Er84c]; the statement is false for $n = 4$, as
witnessed by two equilateral triangles of the same side-length glued together (see
`erdos_132.variants.four_points`).
-/
@[category research open, question, AMS 52]
theorem erdos_132.parts.i : ∀ P : Finset ℝ², 5 ≤ P.card →
    2 ≤ (lowMultiplicityDistances P).ncard := by
  sorry

/--
Must the number of such distances (occurring at least once but between at most $n$ pairs of
points) $\to \infty$ as $n\to \infty$?
-/
@[category research open, question, AMS 52]
theorem erdos_132.parts.ii :
    Tendsto minLowMultiplicityDistances atTop atTop := by
  sorry

/--
Hopf and Pannwitz [HoPa34] proved that the largest distance between points of $A$ can occur at
most $n$ times.
-/
@[category research solved, AMS 52]
theorem erdos_132.variants.hopf_pannwitz (P : Finset ℝ²) (hP : P.Nonempty) :
    distanceMultiplicity P (Metric.diam (P : Set ℝ²)) ≤ P.card := by
  sorry

/--
By [HoPa34] the diameter always occurs at least once but at most $n$ times, so
`erdos_132.parts.i` is equivalent to asking whether a *second* such distance must occur:
besides the diameter, some other distance occurring at least once but between at most $n$
pairs of points.
-/
@[category research open, question, AMS 52]
theorem erdos_132.variants.second_distance : ∀ P : Finset ℝ², 5 ≤ P.card →
    ∃ d ∈ lowMultiplicityDistances P, d ≠ Metric.diam (P : Set ℝ²) := by
  sorry

/--
The claim of `erdos_132.parts.i` is false for $n = 4$, as witnessed by two equilateral
triangles of the same side-length glued together: the common side-length occurs $5 > 4$ times
and the long diagonal is the only distance of multiplicity at most $4$.
-/
@[category research solved, AMS 52]
theorem erdos_132.variants.four_points :
    ∃ P : Finset ℝ², P.card = 4 ∧ (lowMultiplicityDistances P).ncard < 2 := by
  classical
  -- Two equilateral triangles of side `2` sharing the side from `(0, 0)` to `(2, 0)`.
  let p : Fin 4 → ℝ² := ![!₂[0, 0], !₂[2, 0], !₂[1, √3], !₂[1, -√3]]
  -- Every pair is at distance `2`, except the two apexes, at distance `2 √3`.
  have hd : ∀ i j, i ≠ j → dist (p i) (p j) =
      if ({i, j} : Finset (Fin 4)) = {2, 3} then 2 * √3 else 2 := by
    intro i j hij
    have h4 : √4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    fin_cases i <;> fin_cases j <;>
      simp_all +decide [p, EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq]
    all_goals first
      | (norm_num [h4]; done)
      | (rw [Real.sqrt_sq_eq_abs, abs_of_neg (by linarith [Real.sqrt_pos.2 three_pos])]; ring)
      | ring
  have hp : Function.Injective p := by
    intro i j h
    by_contra hij
    have := hd i j hij
    rw [h, dist_self] at this
    split_ifs at this <;> linarith [Real.sqrt_pos.2 three_pos]
  set P := Finset.univ.image p
  have hP : P.card = 4 := by rw [Finset.card_image_of_injective _ hp]; rfl
  have hoff : P.offDiag = Finset.univ.offDiag.image (Prod.map p p) := by
    ext ⟨a, b⟩
    simp only [P, Finset.mem_offDiag, Finset.mem_image, Finset.mem_univ, true_and, Prod.exists,
      Prod.map, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨i, rfl⟩, ⟨j, rfl⟩, h⟩
      exact ⟨i, j, fun hij => h (hij ▸ rfl), rfl, rfl⟩
    · rintro ⟨i, j, hij, rfl, rfl⟩
      exact ⟨⟨i, rfl⟩, ⟨j, rfl⟩, fun h => hij (hp h)⟩
  -- The multiplicity of `d` is computed on the index pairs.
  have hmult : ∀ d, distanceMultiplicity P d =
      (Finset.univ.offDiag.filter fun q : Fin 4 × Fin 4 =>
        (if ({q.1, q.2} : Finset (Fin 4)) = {2, 3} then 2 * √3 else 2) = d).card / 2 := by
    intro d
    rw [distanceMultiplicity, hoff, Finset.filter_image,
      Finset.card_image_of_injective _ (hp.prodMap hp)]
    congr 2
    refine Finset.filter_congr fun q hq => ?_
    rw [Prod.map_fst, Prod.map_snd, hd q.1 q.2 (Finset.mem_offDiag.mp hq).2.2]
  have h2 : 2 * √3 ≠ 2 := by nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  have hsub : lowMultiplicityDistances P ⊆ {2 * √3} := by
    rintro d ⟨hpos, hle⟩
    rw [hmult] at hpos hle
    by_contra hne
    by_cases hd2 : d = 2
    · subst hd2
      simp only [ite_eq_right_iff, h2, imp_false, hP] at hle
      revert hle; decide
    · rw [Finset.filter_false_of_mem fun q _ => by split_ifs <;> tauto] at hpos
      simp at hpos
  refine ⟨P, hP, ?_⟩
  calc (lowMultiplicityDistances P).ncard ≤ ({2 * √3} : Set ℝ).ncard :=
        Set.ncard_le_ncard hsub (Set.finite_singleton _)
    _ < 2 := by simp

/--
Erdős and Fishburn [ErFi95] proved that there are at least two distances occurring at least
once but between at most $n$ pairs of points, for $n = 5$ and $n = 6$.
-/
@[category research solved, AMS 52]
theorem erdos_132.variants.erdos_fishburn (P : Finset ℝ²)
    (hP : P.card = 5 ∨ P.card = 6) :
    2 ≤ (lowMultiplicityDistances P).ncard := by
  sorry

/--
Clemen, Dumitrescu, and Liu [CDL25] have proved that there are always at least two such distances if $A$ is in convex position (that is, no point lies inside the convex hull of the others). They also prove it is true if the set $A$ is 'not too convex', in a specific technical sense.

[CDL25, Theorem 1.2] states this for all point sets in convex position with $n \geq 5$; the
hypothesis $n \geq 5$ is necessary, as the four-point configuration of
`erdos_132.variants.four_points` is in convex position.
-/
@[category research solved, AMS 52]
theorem erdos_132.variants.convex_position (P : Finset ℝ²) (hcard : 5 ≤ P.card)
    (hconv : ConvexIndep (P : Set ℝ²)) :
    2 ≤ (lowMultiplicityDistances P).ncard := by
  sorry

/--
It may be true that there are at least $n^{1-o(1)}$ many such distances. In [Er97e] Erdős offers \$100 for 'any nontrivial result'.
-/
@[category research open, question, AMS 52]
theorem erdos_132.variants.polynomial_count :
    ∃ E : ℕ → ℝ, E =o[atTop] (fun _ => (1 : ℝ)) ∧
      ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (1 - E n) ≤ (minLowMultiplicityDistances n : ℝ) := by
  sorry

end Erdos132
