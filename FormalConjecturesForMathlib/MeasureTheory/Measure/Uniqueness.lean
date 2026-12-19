import Mathlib

open MeasureTheory Set

/-! Uniqueness of a finite measure from its values on a generating pi-system.

Dynkin's pi-system (pi-lambda) theorem, stated at the measure level.
Mathlib provides the induction machinery
(`MeasurableSpace.induction_on_inter`, `IsPiSystem`) but not the
measure-theoretic uniqueness corollary. This is the engine step behind the
spherical (coarea) reduction of the Yang-Mills mass-gap UV engine: the
pushforward radius measure and the surface-density measure agree on the
generating initial segments `Iic a`, carry the same total mass, and hence
are the same measure. -/
namespace MeasureUniqueness

/-- Two finite measures on `α` that agree on a pi-system `s` generating
    the measurable space `m` and carry the same total mass are equal
    (Dynkin pi-system theorem). -/
theorem eq_of_eq_on_piSystem (α : Type*) (m : MeasurableSpace α)
    {μ ν : Measure α}
    (hμ : IsFiniteMeasure μ) (hν : IsFiniteMeasure ν)
    {s : Set (Set α)} (hpi : IsPiSystem s)
    (hgen : m = MeasurableSpace.generateFrom s)
    (h : ∀ t ∈ s, μ t = ν t) (huniv : μ Set.univ = ν Set.univ) :
    μ = ν := by
  apply Measure.ext
  intro t hm
  set_option linter.style.haveILetI false in
  haveI : IsFiniteMeasure μ := hμ
  haveI : IsFiniteMeasure ν := hν
  exact
    @MeasurableSpace.induction_on_inter α m
      (C := fun u (_ : MeasurableSet u) => μ u = ν u) (s := s)
      hgen hpi
      (empty := by rw [measure_empty, measure_empty])
      (basic := fun u ht => h u ht)
      (compl := fun u htm ihu => by
        rw [measure_compl htm (measure_ne_top μ u),
            measure_compl htm (measure_ne_top ν u), huniv, ihu])
      (iUnion := fun f hfd hfm ih => by
        rw [measure_iUnion hfd hfm, measure_iUnion hfd hfm]
        exact tsum_congr fun i => ih i)
      t hm

/-- Specialization to `ℝ`: two finite Borel measures that agree on the
    initial segments `Iic a` and carry the same total mass are equal.
    This is the concrete form consumed by the coarea / shell reduction. -/
theorem eq_of_eq_on_Iic {μ ν : Measure ℝ} (hμ : IsFiniteMeasure μ) (hν : IsFiniteMeasure ν)
    (h : ∀ a : ℝ, μ (Iic a) = ν (Iic a))
    (huniv : μ Set.univ = ν Set.univ) :
    μ = ν := by
  set s : Set (Set ℝ) := range (Iic : ℝ → Set ℝ)
  have hpi : IsPiSystem s := by simpa [s] using isPiSystem_Iic
  have hgen : borel ℝ = MeasurableSpace.generateFrom s := by
    simpa [s] using @borel_eq_generateFrom_Iic ℝ
  exact @eq_of_eq_on_piSystem ℝ (borel ℝ) μ ν hμ hν
    (s := s) (hpi := hpi) (hgen := hgen)
    (h := fun t ht => by
      obtain ⟨a, rfl⟩ := ht
      exact h a) huniv

end MeasureUniqueness
