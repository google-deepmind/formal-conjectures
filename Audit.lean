import FormalConjectures.OEIS.«253187»
import FormalConjectures.OEIS.«255916»
import FormalConjectures.OEIS.«159829»

/-! Check the exact OEIS declarations and their axiom dependencies. -/

open OeisA253187 in
example (r : ℕ) : 0 < countGeneralizedDecagonalIndex r ↔
    ∃ z : ℤ, Nat.generalizedPolygonalNumber 10 z = r :=
  countGeneralizedDecagonalIndex_pos_iff r
#check OeisA253187.countGeneralizedDecagonalIndex_pos_iff
#print axioms OeisA253187.countGeneralizedDecagonalIndex_pos_iff

open OeisA255916 in
example (n : ℕ) : 0 < a n ↔ IsSumOfGmPjPk 7 n 8 9 := a_pos_iff n
#check Finset.sum_pos_iff_of_nonneg
#check OeisA255916.a_pos_iff
#print axioms OeisA255916.a_pos_iff
open OeisA255916 in
example : 0 < a 60 := (a_pos_iff 60).mpr ⟨-2, 1, 4, by decide⟩

example : ¬ ∀ (k : ℕ), 3 ≤ k →
    Set.Infinite {p : ℕ | ∃ n m : ℕ, 1 ≤ n ∧ 1 ≤ m ∧ p.Prime ∧ p = n ^ k + m ^ k} :=
  OeisA159829.conjecture1
#check Nat.Prime.dvd_iff_eq
#check Odd.nat_add_dvd_pow_add_pow
#check OeisA159829.conjecture1
#print axioms OeisA159829.conjecture1
