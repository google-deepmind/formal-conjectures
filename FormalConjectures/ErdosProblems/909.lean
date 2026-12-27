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
# Erdős Problem 909

*References:*
- [erdosproblems.com/909](https://www.erdosproblems.com/909)
- [AnKe67] Anderson, R. D. and Keisler, J. E., *An example in dimension theory*. Proc. Amer.
  Math. Soc. (1967), 709--713.
-/

@[expose] public section

open TopologicalSpace

namespace Erdos909

/--
Let $n\geq 2$. Is there a space $S$ of dimension $n$ such that $S^2$ also has dimension $n$?

The space of rational points in Hilbert space has this property for $n=1$. This was proved for
general $n$ by Anderson and Keisler [AnKe67].

Dimension is the small inductive dimension `smallInductiveDimension`. The space $S$ is required
to be separable and metrizable, as are the examples of [AnKe67]; on such spaces the small
inductive dimension agrees with the large inductive and the covering dimensions.
-/
@[category research solved, question, AMS 54]
theorem erdos_909 :
    ∀ n : ℕ, 2 ≤ n → ∃ (S : Type) (_ : TopologicalSpace S),
      MetrizableSpace S ∧ SeparableSpace S ∧
        smallInductiveDimension S = n ∧ smallInductiveDimension (S × S) = n := by
  sorry

/-- Erdős space: the points of the Hilbert space $\ell^2$ all of whose coordinates are
rational. -/
def erdosSpace : Set (lp (fun _ : ℕ => ℝ) 2) :=
  {x | ∀ i, x i ∈ Set.range ((↑) : ℚ → ℝ)}

/--
The case $n = 1$: the space of rational points in Hilbert space has dimension $1$, and so does its
square.
-/
@[category research solved, AMS 54]
theorem erdos_909.variants.one :
    smallInductiveDimension erdosSpace = 1 ∧
      smallInductiveDimension (erdosSpace × erdosSpace) = 1 := by
  let z : ↥erdosSpace := ⟨0, fun _ ↦ ⟨0, by simp⟩⟩
  choose p hp using fun (a : ↥erdosSpace) i ↦ a.2 i
  have lower : ¬ ZeroDimensionalSpace erdosSpace := open Metric in fun h ↦ by
    obtain ⟨U,H,hz,B⟩ := exists_isClopen_mem_of_isOpen isOpen_ball (mem_ball_self (x := z) one_pos)
    obtain ⟨d, P, R⟩ := exists_continuous_real_forall_closedBall_subset (fun _ : Unit ↦ H.1)
      (fun _ ↦ H.2) (fun _ ↦ le_rfl) (locallyFinite_of_finite _)
    choose q l r using fun x ↦ exists_rat_btwn (half_lt_self (P x))
    let u : ℕ → U := Nat.rec ⟨z, hz⟩ fun i x ↦ ⟨⟨x.1.1 + lp.single 2 i (q x.1 : ℝ), fun j ↦
      ⟨p x.1 j + if j = i then q x.1 else 0, by simp [Pi.single_apply, hp, apply_ite Rat.cast]⟩⟩,
      R () _ x.2 (by simpa [mem_closedBall, Subtype.dist_eq, dist_eq_norm, -Rat.norm_cast_real,
        Real.norm_eq_abs, abs_of_pos ((half_pos (P _)).trans (l _))] using (r x.1).le)⟩
    have e n := Finset.sum_range_induction (fun i ↦ lp.single 2 i (q (u i).1 : ℝ))
      (fun i ↦ (u i).1.1) rfl n (fun _ _ ↦ rfl)
    let b : erdosSpace := ⟨⟨fun i ↦ q (u i).1, memℓp_gen (summable_of_sum_range_le
      (fun _ ↦ by positivity) fun n ↦ (lp.norm_sum_single (p := 2) (by norm_num) _ _).symm.trans_le
        (Real.rpow_le_one (norm_nonneg _) (by simpa [e] using
          (show dist (u n).1.1 0 < 1 from B (u n).2).le) (by positivity)))⟩, fun i ↦ ⟨_, rfl⟩⟩
    have t := lp.hasSum_single (by norm_num) b.1
    exact (half_pos (P b)).not_ge (le_of_tendsto_of_tendsto' (((d.continuous.tendsto b).comp
      ((tendsto_subtype_rng (f := fun n ↦ (u n).1)).2 (t.tendsto_sum_nat.congr e))).div_const 2)
      (tendsto_norm_zero.comp t.summable.tendsto_atTop_zero)
      fun i ↦ by simpa [Real.norm_eq_abs] using! (l (u i).1).le.trans (le_abs_self _))
  have i := isInducing_prodMkLeft (X := ↥erdosSpace) z
  suffices hi : HasSmallInductiveDimensionLE (erdosSpace × erdosSpace) 1 by
    simpa using And.intro (smallInductiveDimension_eq 1 (i.hasSmallInductiveDimensionLE hi) lower)
      (smallInductiveDimension_eq 1 hi (fun h ↦ lower (i.hasSmallInductiveDimensionLT h)))
  let D (x y : erdosSpace × erdosSpace) := dist y.1 x.1 ^ 2 + dist y.2 x.2 ^ 2
  have b (x y) : dist y x^2 ≤ D x y := by simp [D,Prod.dist_eq,max_def,ite_pow,apply_ite,ite_apply]
  refine .succ 1 {U | ∃ x r, U = {y | D x y < r}} (isTopologicalBasis_of_isOpen_of_nhds
    (fun _ ⟨x, _, e⟩ ↦ e ▸ isOpen_lt (by fun_prop) continuous_const) fun x U h H ↦
    (Metric.isOpen_iff.mp H x h).elim fun ε ⟨a, g⟩ ↦ ⟨_, ⟨x, ε^2, rfl⟩, by simp [D, pow_pos a],
    fun y h ↦ g (lt_of_pow_lt_pow_left₀ 2 a.le ((b x y).trans_lt h))⟩) fun _ ⟨c, r, e⟩ ↦ e ▸ ?_
  exact zeroDimensionalSpace_iff_isTopologicalBasis_isClopen.2 (isTopologicalBasis_of_isOpen_of_nhds
    (fun _ h ↦ h.isOpen) fun x U h H ↦ (Metric.isOpen_iff.mp H x h).elim fun ε ⟨a, hs⟩ ↦ by
    have L (y : type_of% x) : D c y.1=r := frontier_lt_subset_eq (by fun_prop) continuous_const y.2
    let f (y : type_of% x) i := (p y.1.1 i+p x.1.1 i-2*p c.1 i)^2+(p y.1.2 i+p x.1.2 i-2*p c.2 i)^2
    have hf (y) : HasSum (fun i ↦ (f y i : ℝ)) (4 * r - D x.1 y.1) := by
      have H (a b : erdosSpace × erdosSpace) := (lp.hasSum_norm (by norm_num) (b.1.1 - a.1.1)).add
        (lp.hasSum_norm (by norm_num) (b.2.1 - a.2.1))
      convert (((H c x.1).add (H c y.1)).mul_left 2).sub (H x.1 y.1) using 1
      all_goals simp [D,Subtype.dist_eq,dist_eq_norm,f,hp,Real.norm_eq_abs,-Subtype.forall] at L ⊢
      all_goals first | exact funext fun _ ↦ by ring | linear_combination -2 * L x - 2 * L y
    obtain ⟨s, h⟩ := ((hf x).eventually_const_lt (u := 4*r - ε^2) (by simp [D, pow_pos a])).exists
    have C i : Continuous (p · i) := Rat.isEmbedding_coe_real.continuous_iff.2 ((continuous_congr
      (hp · i)).2 ((lp.lipschitzWith_one_eval 2 i).continuous.comp continuous_subtype_val))
    obtain ⟨V, H, hv, B⟩ := exists_isClopen_mem_of_isOpen (isOpen_lt continuous_const
      Rat.continuous_coe_real) (show 4 * r - ε ^ 2 < (↑(∑ i ∈ s, f x i) : ℝ) by simpa using h)
    exact ⟨_, H.preimage (f := fun y ↦ ∑ i ∈ s, f y i) (by fun_prop), hv, fun y hy ↦
      hs (lt_of_pow_lt_pow_left₀ 2 a.le ((b x.1 y.1).trans_lt ((sub_lt_sub_iff_left _).mp
        (lt_of_lt_of_le (B hy) ((Rat.cast_sum _ _).trans_le (sum_le_hasSum s
          (fun i _ ↦ Rat.cast_nonneg.mpr (add_nonneg (sq_nonneg _) (sq_nonneg _))) (hf y)))))))⟩)

end Erdos909
