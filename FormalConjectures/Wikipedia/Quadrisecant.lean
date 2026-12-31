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
# Quadrisecants of wild knots

A *quadrisecant* of a knot is given by four collinear points of the knot. Every non-trivial tame
knot or link in $\mathbb{R}^3$ has a quadrisecant [Ku94]. Kuperberg conjectured that every wild arc
has infinitely many quadrisecants [Ku94]. Wikipedia states the conjecture for wild knots.

*References:*
- [Wikipedia: Quadrisecant](https://en.wikipedia.org/wiki/Quadrisecant)
- [Wikipedia: Wild knot](https://en.wikipedia.org/wiki/Wild_knot)
- [Ku94] G. Kuperberg, [*Quadrisecants of knots and links*](https://arxiv.org/abs/math/9712205),
  J. Knot Theory Ramifications **3** (1994), 41–50.
- [FA48] R. H. Fox and E. Artin, *Some wild cells and spheres in three-dimensional space*,
  Ann. of Math. **49** (1948), 979–990.
-/

@[expose] public section

open Module
open scoped EuclideanGeometry

namespace Quadrisecant

/-- A *knot* is the image of an injective continuous map from the circle to $\mathbb{R}^3$. -/
def IsKnot (K : Set ℝ³) : Prop :=
  ∃ f : Circle → ℝ³, Continuous f ∧ Function.Injective f ∧ Set.range f = K

/-- A *link* is the image of an injective continuous map from a disjoint union of finitely many
circles to $\mathbb{R}^3$. -/
def IsLink (L : Set ℝ³) : Prop :=
  ∃ (k : ℕ) (f : Fin k × Circle → ℝ³), Continuous f ∧ Function.Injective f ∧ Set.range f = L

/-- An *arc* is the image of an injective continuous map from $[0, 1]$ to $\mathbb{R}^3$. -/
def IsArc (A : Set ℝ³) : Prop :=
  ∃ f : unitInterval → ℝ³, Continuous f ∧ Function.Injective f ∧ Set.range f = A

/-- A set is *polygonal* if it is a union of finitely many segments. -/
def IsPolygonal (P : Set ℝ³) : Prop :=
  ∃ S : Set (ℝ³ × ℝ³), S.Finite ∧ P = ⋃ e ∈ S, segment ℝ e.1 e.2

/-- A set is *tame* if some homeomorphism of $\mathbb{R}^3$ carries it onto a polygonal set. For
links this is [Ku94, Definition 5.1]. A knot or an arc that is not tame is called *wild*. Wild arcs
exist [FA48]. -/
def IsTame (K : Set ℝ³) : Prop :=
  ∃ h : ℝ³ ≃ₜ ℝ³, IsPolygonal (h '' K)

/-- A link is *trivial* if some homeomorphism of $\mathbb{R}^3$ carries it into a plane. This is the
definition in the introduction of [Ku94]. -/
def IsTrivial (L : Set ℝ³) : Prop :=
  ∃ (h : ℝ³ ≃ₜ ℝ³) (P : AffineSubspace ℝ ℝ³), finrank ℝ P.direction = 2 ∧ h '' L ⊆ P

/-- The *quadrisecants* of $K$ are the sets of four collinear points of $K$. In
[Ku94, Definition 1.5] a quadrisecant is a segment with both endpoints in $K$, together with two
points of $K$ in its interior. This is the same notion, see `mem_quadrisecants_iff`. Four points on
a straight piece of $K$ count as well.

Wikipedia calls a line through four points of $K$ a quadrisecant. Counting lines would give a
stronger statement than the one in [Ku94], because one line can contain infinitely many
quadrisecants. -/
def quadrisecants (K : Set ℝ³) : Set (Finset ℝ³) :=
  {Q | (Q : Set ℝ³) ⊆ K ∧ Q.card = 4 ∧ Collinear ℝ (Q : Set ℝ³)}

/-- **Quadrisecants of wild knots.** Every wild knot in $\mathbb{R}^3$ has infinitely many
quadrisecants. Wikipedia states the conjecture for wild knots and refers to [Ku94]. The statement
counts sets of four collinear points and not lines, see `quadrisecants`. -/
@[category research open, AMS 57]
theorem wild_knot_quadrisecants {K : Set ℝ³} (hK : IsKnot K) (hwild : ¬ IsTame K) :
    (quadrisecants K).Infinite := by
  sorry

/-- **Kuperberg's conjecture** [Ku94, Conjecture 6.4]: every wild arc in $\mathbb{R}^3$ has
infinitely many quadrisecants. -/
@[category research open, AMS 57]
theorem wild_knot_quadrisecants.variants.wild_arc {A : Set ℝ³} (hA : IsArc A)
    (hwild : ¬ IsTame A) : (quadrisecants A).Infinite := by
  sorry

/-- Every non-trivial tame knot or link in $\mathbb{R}^3$ has a quadrisecant
[Ku94, Theorem 1.3]. -/
@[category research solved, AMS 57]
theorem wild_knot_quadrisecants.variants.tame_link {L : Set ℝ³} (hL : IsLink L)
    (htame : IsTame L) (hnontrivial : ¬ IsTrivial L) : (quadrisecants L).Nonempty := by
  sorry

/-- Every knot is a link. -/
@[category API, AMS 57]
theorem IsKnot.isLink {K : Set ℝ³} (hK : IsKnot K) : IsLink K := by
  obtain ⟨f, hf, hfi, rfl⟩ := hK
  refine ⟨1, fun x ↦ f x.2, by fun_prop, fun x y h ↦ ?_, ?_⟩
  · exact Prod.ext (Subsingleton.elim _ _) (hfi h)
  · exact (Prod.snd_surjective (α := Fin 1)).range_comp f

/-- A set of points of $K$ is a quadrisecant if and only if it consists of the endpoints $a, d$ of
a segment and two distinct points $b, c$ in its interior. This is [Ku94, Definition 1.5]. -/
@[category API, AMS 57]
theorem mem_quadrisecants_iff {K : Set ℝ³} {Q : Finset ℝ³} :
    Q ∈ quadrisecants K ↔ (Q : Set ℝ³) ⊆ K ∧
      ∃ a b c d : ℝ³, (Q : Set ℝ³) = {a, b, c, d} ∧ b ≠ c ∧ Sbtw ℝ a b d ∧ Sbtw ℝ a c d := by
  classical
  refine and_congr_right fun _ ↦
    ⟨fun ⟨hQ, hcol⟩ ↦ ?_, fun ⟨a, b, c, d, hQ, hbc, hb, hc⟩ ↦ ⟨?_, ?_⟩⟩
  · obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.1 (hQ ▸ by norm_num : 1 < Q.card)
    have hinj := AffineMap.lineMap_injective ℝ hpq
    obtain ⟨R, -, rfl⟩ : ∃ R : Finset ℝ, (R : Set ℝ) ⊆ Set.univ ∧
        R.image (AffineMap.lineMap p q) = Q := by
      refine Finset.subset_set_image_iff.1 fun x hx ↦ ?_
      simpa using mem_affineSpan_pair_iff_exists_lineMap_eq.1
        (hcol.mem_affineSpan_of_mem_of_ne hp hq hx hpq)
    rw [Finset.card_image_of_injective R hinj, ← R.length_sort (· ≤ ·)] at hQ
    obtain ⟨a, b, c, d, h⟩ := List.length_eq_four.1 hQ
    have hs := List.sbtw_four.1 (hinj.list_sbtw_map_iff.2 (h ▸ R.sortedLT_sort.sbtw))
    refine ⟨_, _, _, _, ?_, hs.1.ne_right, hs.2.1, hs.2.2.1⟩
    rw [← R.sort_toFinset (· ≤ ·), h]
    ext x
    simp
  · rw [show Q = {a, b, c, d} from Finset.coe_injective (by simpa using hQ)]
    have := hb.left_ne_right
    grind [Sbtw]
  · rw [hQ]
    refine (collinear_insert_insert_of_mem_affineSpan_pair hb.wbtw.mem_affineSpan
      hc.wbtw.mem_affineSpan).subset ?_
    grind

/-- A set of points on a round sphere has no quadrisecants, because a line meets the sphere in at
most two points. -/
@[category test, AMS 57]
theorem quadrisecants_eq_empty_of_cospherical {K : Set ℝ³}
    (hK : EuclideanGeometry.Cospherical K) : quadrisecants K = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun Q ⟨hQK, hQ, hcol⟩ ↦ ?_
  obtain ⟨p, hp, q, hq, r, hr, hpq, hpr, hqr⟩ :=
    Finset.two_lt_card.1 (hQ ▸ by norm_num : 2 < Q.card)
  refine affineIndependent_iff_not_collinear_set.1
    (hK.affineIndependent_of_mem_of_ne (hQK hp) (hQK hq) (hQK hr) hpq hpr hqr) (hcol.subset ?_)
  simp [Set.insert_subset_iff, hp, hq, hr]

/-- The unit circle in the plane $x_2 = 0$. -/
def unitCircle : Set ℝ³ := {x | ‖x‖ = 1 ∧ x 2 = 0}

/-- The unit circle is a knot. -/
@[category test, AMS 57]
theorem isKnot_unitCircle : IsKnot unitCircle := by
  have hnorm (x : ℝ³) : ‖x‖ = 1 ↔ x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1 := by
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  refine ⟨fun z ↦ !₂[(z : ℂ).re, (z : ℂ).im, 0], by fun_prop, fun z w h ↦ ?_, ?_⟩
  · exact Circle.ext (Complex.ext (by simpa using congr($h 0)) (by simpa using congr($h 1)))
  · ext x
    constructor
    · rintro ⟨z, rfl⟩
      have := Circle.normSq_coe z
      simp_all [unitCircle, Complex.normSq_apply, ← sq]
    · rintro ⟨h1, h2⟩
      have hz : ‖(⟨x 0, x 1⟩ : ℂ)‖ = 1 := by
        rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_mk]
        linear_combination (hnorm x).1 h1 - x 2 * h2
      refine ⟨⟨⟨x 0, x 1⟩, mem_sphere_zero_iff_norm.2 hz⟩, ?_⟩
      ext i
      fin_cases i <;> simp [h2]

/-- The unit circle is trivial. -/
@[category test, AMS 57]
theorem isTrivial_unitCircle : IsTrivial unitCircle := by
  have : Fact (finrank ℝ ℝ³ = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  refine ⟨.refl _, (ℝ ∙ (EuclideanSpace.single 2 1 : ℝ³))ᗮ.toAffineSubspace, ?_, ?_⟩
  · rw [Submodule.toAffineSubspace_direction]
    exact Submodule.finrank_orthogonal_span_singleton (by simp)
  · rintro _ ⟨x, hx, rfl⟩
    simpa [Submodule.mem_orthogonal_singleton_iff_inner_right,
      EuclideanSpace.inner_single_left] using hx.2

/-- The square $|x_0| + |x_1| = 1$ in the plane $x_2 = 0$ is polygonal. -/
@[category test, AMS 57]
theorem isPolygonal_square : IsPolygonal {x | |x 0| + |x 1| = 1 ∧ x 2 = 0} := by
  let e (i : Fin 3) : ℝ³ := EuclideanSpace.single i 1
  refine ⟨{e 0, -e 0} ×ˢ {e 1, -e 1}, Set.toFinite _, ?_⟩
  ext y
  simp only [Set.mem_iUnion, Set.mem_prod, Prod.exists, exists_prop]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨if 0 ≤ y 0 then e 0 else -e 0, if 0 ≤ y 1 then e 1 else -e 1, by grind, |y 0|, |y 1|,
      abs_nonneg _, abs_nonneg _, h1, ?_⟩
    ext i
    fin_cases i <;> split_ifs <;> simp_all [e, abs_of_neg, abs_of_nonneg]
  · rintro ⟨u, v, ⟨hu, hv⟩, a, b, ha, hb, hab, rfl⟩
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
      simpa [e, abs_of_nonneg, ha, hb] using hab

/-- The unit circle is tame. The homeomorphism $x \mapsto (x_i |x_i|)_i$ of $\mathbb{R}^3$ carries
it onto a square. -/
@[category test, AMS 57]
theorem isTame_unitCircle : IsTame unitCircle := by
  have hmono : StrictMono fun t : ℝ ↦ t * |t| := fun a b h ↦ by
    cases abs_cases a <;> cases abs_cases b <;> dsimp only <;> nlinarith
  have hsurj : Function.Surjective fun t : ℝ ↦ t * |t| := fun y ↦ by
    obtain hy | hy := le_total 0 y
    · exact ⟨√y, by simp [abs_of_nonneg, hy]⟩
    · exact ⟨-√(-y), by simp [abs_of_nonneg, hy]⟩
  let e := PiLp.homeomorph 2 fun _ : Fin 3 ↦ ℝ
  let h : ℝ³ ≃ₜ ℝ³ := (e.trans <| .piCongrRight fun _ ↦
    (hmono.orderIsoOfSurjective _ hsurj).toHomeomorph).trans e.symm
  have hh (x : ℝ³) (i : Fin 3) : h x i = x i * |x i| := rfl
  refine ⟨h, (?_ : h '' unitCircle = _) ▸ isPolygonal_square⟩
  ext y
  obtain ⟨x, rfl⟩ := h.surjective y
  rw [h.injective.mem_set_image]
  simp +contextual [unitCircle, hh, EuclideanSpace.norm_eq, Fin.sum_univ_three, ← sq,
    and_congr_left_iff]

/-- The unit circle has no quadrisecants. It is a tame and trivial knot. So the conjecture needs the
word "wild", and the theorem on tame links needs the word "non-trivial". -/
@[category test, AMS 57]
theorem quadrisecants_unitCircle : quadrisecants unitCircle = ∅ :=
  quadrisecants_eq_empty_of_cospherical ⟨0, 1, fun x hx ↦ by simpa using hx.1⟩

end Quadrisecant
