import FormalConjectures.Wikipedia.LehmerMahlerMeasureProblem

/-! Two infimum criteria for the Lehmer questions. -/

namespace Batch086

open Polynomial LehmerMahlerMeasureProblem

theorem lower_iff (w : ℤ[X]) (hw : 1 < mahlerMeasureZ w) (r : ℝ) :
    r ≤ lehmerConstant ↔ ∀ f : ℤ[X], 1 < mahlerMeasureZ f → r ≤ mahlerMeasureZ f := by
  let S : Set ℝ := {m | ∃ f : ℤ[X], 1 < mahlerMeasureZ f ∧ mahlerMeasureZ f = m}
  have hb : BddBelow S := by
    refine ⟨1, ?_⟩
    rintro _ ⟨f, hf, rfl⟩
    exact hf.le
  change r ≤ sInf S ↔ _
  constructor
  · intro h f hf
    exact h.trans (csInf_le hb ⟨f, hf, rfl⟩)
  · intro h
    apply le_csInf (show S.Nonempty from ⟨_, w, hw, rfl⟩)
    rintro _ ⟨f, hf, rfl⟩
    exact h f hf

theorem failure_iff (w : ℤ[X]) (hw : 1 < mahlerMeasureZ w) :
    ¬ 1 < lehmerConstant ↔ ∀ ε : ℝ, 0 < ε →
      ∃ f : ℤ[X], 1 < mahlerMeasureZ f ∧ mahlerMeasureZ f < 1 + ε := by
  constructor
  · intro h ε he
    by_contra! hbad
    exact h (lt_of_lt_of_le (by linarith : 1 < 1 + ε) ((lower_iff w hw _).mpr hbad))
  · intro h hgap
    obtain ⟨f, hf, hlt⟩ := h (lehmerConstant - 1) (by linarith)
    have := (lower_iff w hw _).mp le_rfl f hf
    linarith

#print axioms lower_iff
#print axioms failure_iff

end Batch086
