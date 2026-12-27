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
# Mathoverflow 334853: Every positive integer as the rank of an elliptic curve

For every positive integer $n$, is there a number field $K$ and an elliptic curve $E / K$ such that
the Mordell--Weil group $E(K)$ has rank $n$? The set of ranks that occur is unbounded, but it is not
known whether every positive integer occurs. For a fixed number field the analogous question is
expected to have a negative answer, but that is also open.

*References:*
- [mathoverflow/334853](https://mathoverflow.net/questions/334853).
-/

@[expose] public section

namespace Mathoverflow334853

open WeierstrassCurve

/-- For every positive integer $n$, is there a number field $K$ and an elliptic curve $E / K$ whose
Mordell--Weil group $E(K)$ has rank $n$? -/
@[category research open, question, AMS 11 14]
theorem mathoverflow_334853 :
    ∀ n : ℕ, 0 < n → ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : DecidableEq K)
      (E : Affine K) (_ : E.IsElliptic), Module.finrank ℤ E.Point = n := by
  sorry

end Mathoverflow334853
