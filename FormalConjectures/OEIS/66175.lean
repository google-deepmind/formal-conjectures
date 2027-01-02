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
# OEIS A066175

Numbers $k$ such that $\sigma(\phi(\sigma(k))) = k$. It is conjectured that every such $k$
is of the form $2^m - 1$ where $m=1$, $k$ is a Mersenne prime, or $\sigma(k) = 3 \cdot 2^{m-1}$.

*References:*
- [OEIS A066175](https://oeis.org/A066175)
-/

@[expose] public section


namespace OeisA066175

/--
The conjecture that every $k \in \mathbb{N}$ satisfying $\sigma(\phi(\sigma(k))) = k$
is of the form $2^m - 1$ for some $m$ satisfying the specified constraints.
-/
@[category research open, AMS 11]
theorem sigma_totient_sigma_eq_self_forms :
    ∀ k : ℕ, 0 < k → (ArithmeticFunction.sigma 1 (Nat.totient (ArithmeticFunction.sigma 1 k)) = k) →
      ∃ m : ℕ, 0 < m ∧ k = 2 ^ m - 1 ∧
        (m = 1 ∨ Nat.Prime k ∨ ArithmeticFunction.sigma 1 k = 3 * 2 ^ (m - 1)) := by
  sorry

end OeisA066175
