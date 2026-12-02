import OMAReductions.R_oeis_a254130_R1

theorem OMA.solution : OMA.R_oeis_a254130_R1.H1 := by
  show (16 : ℕ) ∈ {n : ℕ | OMA.S_oeis_a254130.ExclusionaryFactorial n}
  rw [Set.mem_setOf_eq]
  unfold OMA.S_oeis_a254130.ExclusionaryFactorial
  decide
