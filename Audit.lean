import FormalConjectures.OEIS.«255916»

open OeisA255916 in
example (n : ℕ) : 0 < a n ↔ IsSumOfGmPjPk 7 n 8 9 := a_pos_iff n
#check Finset.sum_pos_iff_of_nonneg
#check OeisA255916.a_pos_iff
#print axioms OeisA255916.a_pos_iff
open OeisA255916 in
example : 0 < a 60 := (a_pos_iff 60).mpr ⟨-2, 1, 4, by decide⟩
