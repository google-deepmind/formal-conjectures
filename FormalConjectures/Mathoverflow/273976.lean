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
# Mathoverflow 273976: Groups of order $2^p - 1$

Let $p$ be a prime number. Is every group of order $2^p - 1$ abelian? As noted in the comments,
this depends on the prime factorization of $2^p - 1$. It is an old open problem whether $2^p - 1$
is squarefree for every prime $p$; if so, the question asks whether every group of order
$2^p - 1$ is cyclic.

*References:*
- [mathoverflow/273976](https://mathoverflow.net/questions/273976)
-/

@[expose] public section

namespace Mathoverflow273976

/-- For every prime $p$, is every group of order $2^p - 1$ abelian? -/
@[category research open, question, AMS 11 20]
theorem mathoverflow_273976 :
    ∀ (p : ℕ), p.Prime → ∀ (G : Type) [Group G] [Finite G],
      Nat.card G = 2 ^ p - 1 → ∀ a b : G, a * b = b * a := by
  sorry

end Mathoverflow273976
