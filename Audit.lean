import FormalConjectures.OEIS.«159829»
import FormalConjectures.OEIS.«7406»
import FormalConjectures.OEIS.«51903»
import FormalConjectures.OEIS.«69922»
import FormalConjectures.OEIS.«78680»
import FormalConjectures.OEIS.«78729»
import FormalConjectures.OEIS.«80101»
import FormalConjectures.OEIS.«91591»
import FormalConjectures.OEIS.«105210»
import FormalConjectures.OEIS.«109671»
import FormalConjectures.OEIS.«113609»

/-! Check the exact OEIS declarations and their axiom dependencies. -/

example : ¬ ∀ (k : ℕ), 3 ≤ k →
    Set.Infinite {p : ℕ | ∃ n m : ℕ, 1 ≤ n ∧ 1 ≤ m ∧ p.Prime ∧ p = n ^ k + m ^ k} :=
  OeisA159829.conjecture1
#check Nat.Prime.dvd_iff_eq
#check Odd.nat_add_dvd_pow_add_pow
#check OeisA159829.conjecture1
#print axioms OeisA159829.conjecture1

#print axioms OeisA7406.a_0
#print axioms OeisA7406.a_1
#print axioms OeisA7406.a_2
#print axioms OeisA7406.a_3
#print axioms OeisA7406.a_4

#print axioms OeisA51903.a_1
#print axioms OeisA51903.a_2
#print axioms OeisA51903.a_3
#print axioms OeisA51903.a_4
#print axioms OeisA51903.a_5

#print axioms OeisA69922.a_4
#print axioms OeisA69922.a_5

#print axioms OeisA78680.a_1
#print axioms OeisA78680.a_2
#print axioms OeisA78680.a_3
#print axioms OeisA78680.a_4
#print axioms OeisA78680.a_5

#print axioms OeisA78729.a_1
#print axioms OeisA78729.a_2
#print axioms OeisA78729.a_3
#print axioms OeisA78729.a_5
#print axioms OeisA78729.a_6

#print axioms OeisA80101.a_1
#print axioms OeisA80101.a_2
#print axioms OeisA80101.a_3
#print axioms OeisA80101.a_4

#print axioms OeisA91591.a_0
#print axioms OeisA91591.a_1
#print axioms OeisA91591.a_2
#print axioms OeisA91591.a_3
#print axioms OeisA91591.a_4

#print axioms OeisA105210.a_1
#print axioms OeisA105210.a_2
#print axioms OeisA105210.a_3
#print axioms OeisA105210.a_4
#print axioms OeisA105210.a_5

#print axioms OeisA109671.a_1
#print axioms OeisA109671.a_2
#print axioms OeisA109671.a_3
#print axioms OeisA109671.a_4
#print axioms OeisA109671.a_5

#print axioms OeisA113609.a_1
#print axioms OeisA113609.a_2
#print axioms OeisA113609.a_3
#print axioms OeisA113609.a_4
#print axioms OeisA113609.a_5
