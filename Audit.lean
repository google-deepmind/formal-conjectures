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
import FormalConjectures.OEIS.«7918»
import FormalConjectures.OEIS.«167918»
import FormalConjectures.OEIS.«182126»

/-! Verify the dependencies of the OEIS tests and API lemmas. -/

#print axioms OeisA7918.a_spec
#print axioms OeisA7918.isApOfNPrimes.a_le_start
#print axioms OeisA7918.a_eq_sInf_iff
#print axioms OeisA7918.all_lengths_iff_prime_lengths

#print axioms OeisA167918.S_strictMono
#print axioms OeisA167918.a_ne_zero_iff
#print axioms OeisA167918.S_a_eq_double_iff

#print axioms OeisA182126.a_eq_gap_product_iff
#print axioms OeisA182126.prime_values_le_61
#print axioms OeisA182126.prime_values_of_gap_identity
