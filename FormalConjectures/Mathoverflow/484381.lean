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
# Mathoverflow 484381: Products of Ramanujan tau values as perfect powers

Let $\tau$ be Ramanujan's tau function. Zhi-Wei Sun asked whether
$|\tau(m)\tau(n)|$ can be a perfect power for distinct positive integers $m$ and $n$, where
a perfect power is a number $k^e$ with integers $k,e\ge 2$. He conjectured that the answer is
negative. Since $\tau(1)=1$, a negative answer also implies that no single value $|\tau(n)|$
is a perfect power.

*References:*
- [mathoverflow/484381](https://mathoverflow.net/questions/484381).
- Asked by [*Zhi-Wei Sun*](https://mathoverflow.net/users/124654/zhi-wei-sun).
- [OEIS A000594](https://oeis.org/A000594).
-/

@[expose] public section

namespace Mathoverflow484381

/-- Are there distinct positive integers $m,n$ such that $|\tau(m)\tau(n)|=k^e$ for some
integers $k,e\ge 2$? -/
@[category research open, question, AMS 11]
theorem mathoverflow_484381 :
    ∃ m n k e : ℕ, 0 < m ∧ 0 < n ∧ m ≠ n ∧ 2 ≤ k ∧ 2 ≤ e ∧
      (RamanujanTau.τ m * RamanujanTau.τ n).natAbs = k ^ e := by
  sorry

end Mathoverflow484381
