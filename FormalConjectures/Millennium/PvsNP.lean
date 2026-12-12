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

Since $\mathsf{P} \subseteq \mathsf{NP}$, separating the classes requires a binary language in
$\mathsf{NP}$ that no deterministic polynomial-time machine decides. For such a language,
a polynomial-time verifier accepts exactly the positive instances given a suitable certificate
of polynomially bounded length.

The verifier takes a pair of binary strings. For an input of length $n$ and a certificate of
length $m$, the encoded pair has length $6n + 3m + 1$
(`BitstringEncoding.length_bitEncode_prod_bitstring`).

*References:*
- Stephen Cook,
  [The P versus NP Problem](https://www.claymath.org/wp-content/uploads/2022/06/pvsnp.pdf), §1.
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

end ComplexityTheory
