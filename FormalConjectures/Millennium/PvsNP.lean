/-
Copyright 2025 The Formal Conjectures Authors.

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
# P versus NP

This file states the P versus NP problem and the textbook inclusion of P in P/poly.

*References:*
- [Wikipedia](https://en.wikipedia.org/wiki/P_versus_NP_problem)
- [The Clay Institute](https://www.claymath.org/millennium/p-vs-np/)
-/

@[expose] public section

namespace ComplexityTheory

/--
**P ≠ NP**:

The conjecture that the complexity classes P and NP are not equal.
-/
@[category research open, AMS 68]
theorem P_ne_NP : P ≠ NP := by sorry

/--
**$P \subseteq \mathsf{P/poly}$**:

Every language in $P$ is decided by a polynomial-size family of straight-line Boolean circuits.

A polynomial-time multi-stack machine yields, for each input length, one circuit on the basis
of constants, inputs, negation, conjunction, and disjunction. The length of that circuit is
bounded by a polynomial in the input length.
See Theorem 6.6 of Arora and Barak, *Computational Complexity: A Modern Approach*,
Cambridge University Press, 2009, and
[Wikipedia: P/poly](https://en.wikipedia.org/wiki/P/poly).
-/
@[category textbook, AMS 68]
theorem P_subset_InPPoly : P ⊆ InPPoly :=
  Pin.p_subset_InPPoly

end ComplexityTheory
