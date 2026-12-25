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
# Partition regularity of Pythagorean triples

For every positive integer $r$ and every $r$-coloring of the positive integers, there exist
positive integers $x, y, z$ satisfying $x^2 + y^2 = z^2$ such that $x, y, z$ all receive the
same color.

The case $r = 2$ is the Boolean Pythagorean triples problem, solved by Heule, Kullmann, and
Marek. The case $r \ge 3$ remains open.

*References:*
- [Wikipedia](https://en.wikipedia.org/wiki/Boolean_Pythagorean_triples_problem)
- P. Erdős and R. L. Graham (1980), *Old and New Problems and Results in Combinatorial Number
  Theory*.
-/

@[expose] public section

namespace PythagoreanTriplesPartitionRegularity

/-- A positive integer Pythagorean triple: positive integers `x`, `y`, `z` with
`x^2 + y^2 = z^2`. -/
def IsPythagoreanTriple (x y z : ℕ) : Prop :=
  0 < x ∧ 0 < y ∧ 0 < z ∧ x ^ 2 + y ^ 2 = z ^ 2

/-- A coloring of the natural numbers contains a monochromatic Pythagorean triple if there are
positive integers `x`, `y`, `z` with `x^2 + y^2 = z^2` whose colors all agree. Values of the
coloring at `0` are irrelevant. -/
def HasMonochromaticPythagoreanTriple {r : ℕ} (c : ℕ → Fin r) : Prop :=
  ∃ x y z : ℕ, IsPythagoreanTriple x y z ∧ c x = c y ∧ c y = c z

@[category test, AMS 11]
theorem isPythagoreanTriple_3_4_5 : IsPythagoreanTriple 3 4 5 := by
  unfold IsPythagoreanTriple
  norm_num

@[category test, AMS 11]
theorem monochromatic_one_color (c : ℕ → Fin 1) :
    HasMonochromaticPythagoreanTriple c := by
  refine ⟨3, 4, 5, ?_, ?_, ?_⟩
  · unfold IsPythagoreanTriple
    norm_num
  · exact Subsingleton.elim _ _
  · exact Subsingleton.elim _ _

/--
Partition regularity of Pythagorean triples: for every positive integer $r$ and every
$r$-coloring of the positive integers, some Pythagorean triple is monochromatic.
-/
@[category research open, AMS 5]
theorem pythagorean_triples_partition_regular (r : ℕ) (_ : 0 < r) (c : ℕ → Fin r) :
    HasMonochromaticPythagoreanTriple c := by
  sorry

end PythagoreanTriplesPartitionRegularity
