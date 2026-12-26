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
public import FormalConjectures.Wikipedia.RamanujanTau

/-!
# Mathoverflow 484936: Pythagorean triples among values of Ramanujan's tau function

Zhi-Wei Sun conjectured that there are no positive integers $k,m,n$ such that
$\tau(k)^2+\tau(m)^2=\tau(n)^2$, where $\tau$ is Ramanujan's tau function. This conjecture
implies Lehmer's conjecture that $\tau$ never vanishes on positive integers.

*References:*
- [mathoverflow/484936](https://mathoverflow.net/questions/484936).
- Asked by [*Zhi-Wei Sun*](https://mathoverflow.net/users/124654/zhi-wei-sun).
- [OEIS A000594](https://oeis.org/A000594).
-/

@[expose] public section

namespace Mathoverflow484936

/-- There are no positive integers $k,m,n$ with
$\tau(k)^2+\tau(m)^2=\tau(n)^2$. -/
@[category research open, AMS 11]
theorem mathoverflow_484936 :
    ∀ k m n : ℕ, 0 < k → 0 < m → 0 < n →
      RamanujanTau.τ k ^ 2 + RamanujanTau.τ m ^ 2 ≠ RamanujanTau.τ n ^ 2 := by
  sorry

end Mathoverflow484936
