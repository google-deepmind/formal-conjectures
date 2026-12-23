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
# Mahler's problem on irrational algebraic numbers in the Cantor set

In his 1984 paper *Some suggestions for further research* [Ma84, §2, pp. 102–103], Kurt Mahler
asked how closely irrational elements of Cantor's set can be approximated by rational numbers,
and, as a separate question, whether there are irrational algebraic numbers in Cantor's set:
"In particular, are there any irrational algebraic numbers in Cantor's set?"

Let $C \subseteq [0, 1]$ denote the classical middle-third Cantor set, `cantorSet`, consisting of
all real numbers admitting a base-$3$ expansion using only the digits $0$ and $2$
(`cantorSet_eq_zero_two_ofDigits`).

The problem of whether $C$ contains any irrational algebraic number remains completely open
(even for quadratic irrationals). The prevailing conjecture is that every irrational element
of $C$ is transcendental.

## References
* [Ma84] K. Mahler, *Some suggestions for further research*,
  Bull. Austral. Math. Soc. 29 (1984), no. 1, 101–108.
* [Bu12] Y. Bugeaud, *Distribution Modulo One and Diophantine Approximation*,
  Cambridge Tracts in Mathematics 193, Cambridge University Press (2012).
-/

@[expose] public section

namespace MahlerCantorSet

/-- **Mahler's Cantor set problem** [Ma84, §2]: are the irrational elements of the middle-third
Cantor set necessarily transcendental?

The prevailing conjecture is that the answer is yes, i.e., that the middle-third Cantor set
contains no irrational algebraic number. -/
@[category research open, question, AMS 11]
theorem mahler_cantor_set_problem :
    ¬ ∃ x ∈ cantorSet, Irrational x ∧ IsAlgebraic ℚ x := by
  sorry

end MahlerCantorSet
