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
import FormalConjectures.OEIS.«234246»
import FormalConjectures.OEIS.«236998»
import FormalConjectures.OEIS.«223086»
import FormalConjectures.OEIS.«113213»

/-! Verify the dependencies of the OEIS tests and API lemmas. -/

#print axioms OeisA234246.a_pos_iff

#print axioms OeisA236998.a_pos_iff
#print axioms OeisA236998.totient_product_add_one_iff
#print axioms OeisA236998.conjecture_2_iff_a234246_conjecture_5

#print axioms OeisA223086.step_injective
#print axioms OeisA223086.injective_iff_no_return
#print axioms OeisA223086.injective_iff_tendsto

#print axioms OeisA113213.isLeast_a
#print axioms OeisA113213.pair_iff_sum
#print axioms OeisA113213.conjecture_iff_bounded_pair
