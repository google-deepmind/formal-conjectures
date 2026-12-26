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
public import FormalConjectures.OEIS.«1599»

/-!
# Mathoverflow 516938: Deficient Ore harmonic numbers

A positive integer $n$ is an Ore harmonic number if the harmonic mean of its positive divisors,
$n\tau(n)/\sigma(n)$, is an integer. These are the numbers in OEIS A001599.
The question is whether $1$ is the only deficient Ore harmonic number. Goto and Shibata raised
this question as Problem 6 in their 2004 paper and showed that no counterexample has harmonic
mean at most $300$.

This is distinct from Ore's conjecture that $1$ is the only odd Ore harmonic number.

*References:*
- [mathoverflow/516938](https://mathoverflow.net/questions/516938).
- Asked by Frédéric-Jean FICHEPAIN.
- [GS04] T. Goto and S. Shibata, *All numbers whose positive divisors have integral harmonic
  mean up to 300*, Math. Comp. 73 (2004), 475–491.
-/

@[expose] public section

namespace Mathoverflow516938

/-- Is every Ore harmonic number $n>1$ perfect or abundant, that is, does it satisfy
$\sigma(n)\ge 2n$? -/
@[category research open, question, AMS 11]
theorem mathoverflow_516938 :
    ∀ n : ℕ, 1 < n → OeisA1599.A n → 2 * n ≤ ∑ d ∈ n.divisors, d := by
  sorry

end Mathoverflow516938
