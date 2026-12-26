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
# Mathoverflow 301129: Primitive roots of the form $5^k+10^m$

Zhi-Wei Sun asked whether every prime $p>7$ has a primitive root $g$ with $0<g<p$ of the
form $5^k+10^m$, where $k,m$ are nonnegative integers. He verified this for all primes
$7<p<10^9$.

*References:*
- [mathoverflow/301129](https://mathoverflow.net/questions/301129).
- Asked by [*Zhi-Wei Sun*](https://mathoverflow.net/users/124654/zhi-wei-sun).
- [OEIS A305048](https://oeis.org/A305048).
- [Z.-W. Sun, New observations on primitive roots modulo primes](https://arxiv.org/abs/1405.0290).
-/

@[expose] public section

namespace Mathoverflow301129

/-- For every prime $p>7$, are there nonnegative integers $k,m$ such that
$5^k+10^m<p$ and $5^k+10^m$ is a primitive root modulo $p$? -/
@[category research open, question, AMS 11]
theorem mathoverflow_301129 :
    ∀ p : ℕ, p.Prime → 7 < p → ∃ k m : ℕ,
      5 ^ k + 10 ^ m < p ∧
      orderOf ((5 ^ k + 10 ^ m : ℕ) : ZMod p) = p - 1 := by
  sorry

end Mathoverflow301129
