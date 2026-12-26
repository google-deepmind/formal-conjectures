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
# Mathoverflow 515444: Irreducibility of characteristic polynomials of shifted Pascal matrices

Define the matrix $(P_n)_{ij}=\binom{i+1}{j}$ for $0\le i,j<n$, obtained by starting one row
later than in the usual Pascal matrix. The characteristic polynomials $\det(tI_n-P_n)$ were
computed to be irreducible over $\mathbb Q$ for $1\le n\le100$.

*References:*
- [mathoverflow/515444](https://mathoverflow.net/questions/515444).
- Asked by [*Philip Weiss*](https://mathoverflow.net/users/477593/philip-weiss).
-/

@[expose] public section

namespace Mathoverflow515444

/-- The shifted Pascal matrix with entries $\binom{i+1}{j}$ for $0\le i,j<n$, over $\mathbb Q$. -/
def shiftedPascal (n : ℕ) : Matrix (Fin n) (Fin n) ℚ :=
  fun i j => ((i.val + 1).choose j.val : ℚ)

/-- Is the characteristic polynomial of the shifted Pascal matrix irreducible over $\mathbb Q$
for every $n\ge1$? -/
@[category research open, question, AMS 11 12 15]
theorem mathoverflow_515444 :
    ∀ n : ℕ, 1 ≤ n → Irreducible (shiftedPascal n).charpoly := by
  sorry

end Mathoverflow515444
