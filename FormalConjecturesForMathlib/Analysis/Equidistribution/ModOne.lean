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

public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.Topology.Instances.AddCircle.Defs

@[expose] public section

open scoped Topology

/--
A sequence `(s_1, s_2, s_3, ...)` of real numbers is said to be equidistributed on
an interval `[a, b]` if for every subinterval `[c, d]` of `[a, b]` we have
`lim_{n→ ∞} |{s_1, ..., s_n} ∩ [c, d]| / n = (d - c)/(b-a)`
-/
def IsEquidistributed (a b : ℝ) (s : ℕ → ℝ) : Prop :=
  ∀ c d, c ≤ d → Set.Icc c d ⊆ Set.Icc a b →
  Filter.atTop.Tendsto (fun n => ((Finset.range n).filter
    fun m => s m ∈ Set.Icc c d).card / (n : ℝ)) (𝓝 <| (d - c) / (b - a))

/--
A sequence `(s_1, s_2, s_3, ...)` of real numbers is said to be equidistributed
modulo 1 or uniformly distributed modulo 1 if the sequence of the fractional parts of
`a_n`, denoted by `(a_n)` or by `a_n − ⌊a_n⌋`, is equidistributed in the interval `[0, 1]`.
-/
def IsEquidistributedModuloOne (s : ℕ → ℝ) : Prop :=
  IsEquidistributed 0 1 (fun n => Int.fract (s n))

/-- A sequence that is equidistributed modulo 1 is dense modulo 1. -/
theorem IsEquidistributedModuloOne.dense_range {s : ℕ → ℝ} (h : IsEquidistributedModuloOne s) :
    Dense (Set.range fun n => (s n : AddCircle (1 : ℝ))) := by
  have key (y : ℝ) : ((Int.fract y : ℝ) : AddCircle (1 : ℝ)) = y := by
    rw [QuotientAddGroup.eq]
    exact ⟨⌊y⌋, by simp [← Int.self_sub_floor]⟩
  rw [dense_iff_inter_open]
  rintro U hU ⟨p, hp⟩
  obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective p
  set t := Int.fract q
  have hpt : ((t : ℝ) : AddCircle (1 : ℝ)) ∈ U := (key q).symm ▸ hp
  have hpre : IsOpen ((↑) ⁻¹' U : Set ℝ) := hU.preimage (AddCircle.continuous_mk' 1)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hpre t hpt
  set d := min (t + ε / 2) 1
  have htd : t < d := lt_min (by linarith) (Int.fract_lt_one q)
  have hlim := h t d htd.le (Set.Icc_subset_Icc (Int.fract_nonneg q) (min_le_right _ _))
  have hpos : (0 : ℝ) < (d - t) / (1 - 0) := by simpa using htd
  obtain ⟨n, hn⟩ := (hlim.eventually (lt_mem_nhds hpos)).exists
  obtain ⟨m, hm⟩ : ((Finset.range n).filter fun m => Int.fract (s m) ∈ Set.Icc t d).Nonempty :=
    Finset.card_pos.1 <| Nat.pos_of_ne_zero fun h0 => by
      simp only [h0, Nat.cast_zero, zero_div, lt_irrefl] at hn
  obtain ⟨-, hm⟩ := Finset.mem_filter.1 hm
  refine ⟨_, ?_, m, rfl⟩
  have hmem : Int.fract (s m) ∈ Metric.ball t ε := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hm.1, hm.2, min_le_left (t + ε / 2) 1]
  simpa [key] using hball hmem

open Filter Set in
/-- To test equidistribution modulo one, it suffices to count fractional parts at or
below each dyadic rational in $[0,1]$. -/
theorem isEquidistributedModuloOne_iff_dyadic {s : ℕ → ℝ} :
    IsEquidistributedModuloOne s ↔
      ∀ k a : ℕ, a ≤ 2 ^ k →
        Tendsto (fun N : ℕ => (((Finset.range N).filter fun n =>
          Int.fract (s n) ≤ (a : ℝ) / 2 ^ k).card : ℝ) / N) atTop (𝓝 ((a : ℝ) / 2 ^ k)) := by
  constructor
  · intro h k a ha
    have ha' : (a : ℝ) / 2 ^ k ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast ha)
    simpa only [mem_Icc, Int.fract_nonneg, true_and, sub_zero, div_one] using
      h 0 ((a : ℝ) / 2 ^ k) (by positivity) (Icc_subset_Icc le_rfl ha')
  intro h
  let f (n : ℕ) := Int.fract (s n)
  let F (p : ℕ → Prop) [DecidablePred p] (N : ℕ) := (((Finset.range N).filter p).card : ℝ) / N
  have mono {p q : ℕ → Prop} [DecidablePred p] [DecidablePred q] (h : ∀ n, p n → q n)
      (N : ℕ) : F p N ≤ F q N :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card
      (Finset.monotone_filter_right _ fun n _ => h n))) (Nat.cast_nonneg _)
  have between {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ 1) :
      ∃ k a : ℕ, a ≤ 2 ^ k ∧ x < (a : ℝ) / 2 ^ k ∧ (a : ℝ) / 2 ^ k < y := by
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (y - x)⁻¹ (one_lt_two : (1 : ℝ) < 2)
    obtain ⟨z, hz, hz'⟩ := exists_div_btwn (n := 2 ^ k) hxy (by simpa using hk)
    push_cast at hz hz'
    have hz0 : (0 : ℝ) < z := (div_pos_iff_of_pos_right (by positivity)).mp (hx.trans_lt hz)
    lift z to ℕ using (by exact_mod_cast hz0.le : (0 : ℤ) ≤ z)
    push_cast at hz hz'
    exact ⟨k, z, by exact_mod_cast (div_le_one (by positivity)).mp (hz'.le.trans hy), hz, hz'⟩
  -- Approximate both strict and non-strict cuts by the same dyadic cuts.
  have cut (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) (p : ℕ → Prop) [DecidablePred p]
      (lo : ∀ n, f n < x → p n) (hi : ∀ n, p n → f n ≤ x) :
      Tendsto (F p) atTop (𝓝 x) := by
    refine tendsto_order.mpr ⟨fun y hy => ?_, fun y hy => ?_⟩
    · by_cases hneg : y < 0
      · exact Eventually.of_forall fun N => hneg.trans_le (by unfold F; positivity)
      obtain ⟨k, a, ha, hl, hu⟩ := between (not_lt.mp hneg) hy hx.2
      filter_upwards [(h k a ha).eventually (lt_mem_nhds hl)] with N hN
      exact lt_of_lt_of_le hN (mono (fun n hn => lo n (lt_of_le_of_lt hn hu)) N)
    by_cases ho : 1 < y
    · filter_upwards [eventually_gt_atTop 0] with N hN
      exact lt_of_le_of_lt ((div_le_one (by positivity)).mpr (Nat.cast_le.mpr
        ((Finset.card_filter_le _ _).trans_eq (Finset.card_range N)))) ho
    obtain ⟨k, a, ha, hl, hu⟩ := between hx.1 hy (not_lt.mp ho)
    filter_upwards [(h k a ha).eventually (gt_mem_nhds hu)] with N hN
    exact lt_of_le_of_lt (mono (fun n hn => (hi n hn).trans hl.le) N) hN
  -- Count [c, d] by subtracting the strict lower cut from the closed upper cut.
  intro c d hcd hs
  have hd := cut d (hs ⟨hcd, le_rfl⟩) (fun n => f n ≤ d) (fun _ => le_of_lt) (fun _ => id)
  have hc := cut c (hs ⟨le_rfl, hcd⟩) (fun n => f n < c) (fun _ => id) (fun _ => le_of_lt)
  rw [sub_zero, div_one]
  refine (hd.sub hc).congr' (Eventually.of_forall fun N => ?_)
  have hsub : ((Finset.range N).filter fun n => f n < c) ⊆
      ((Finset.range N).filter fun n => f n ≤ d) :=
    Finset.monotone_filter_right _ fun _ _ hn => hn.le.trans hcd
  dsimp only [F]
  rw [← sub_div, ← Nat.cast_sub (Finset.card_le_card hsub), ← Finset.card_sdiff_of_subset hsub]
  congr 3
  ext n
  simp only [Finset.mem_sdiff, Finset.mem_filter, mem_Icc, f]
  grind
