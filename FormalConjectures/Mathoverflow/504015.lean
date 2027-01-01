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
# Mathoverflow 504015: Primes that are primitive roots modulo a larger prime

For every prime $q$, is there a prime $p > q$ such that $q$ is a primitive root modulo $p$?
The condition $p > q$ excludes the trivial case $p = 2$, modulo which every odd prime is a
primitive root. A positive answer would follow from Artin's conjecture on primitive roots.

*References:*
- [mathoverflow/504015](https://mathoverflow.net/questions/504015)
-/

@[expose] public section

namespace Mathoverflow504015

/-- For every prime $q$, is there a prime $p > q$ such that $q$ has multiplicative order
$p - 1$ modulo $p$? -/
@[category research open, question, AMS 11]
theorem mathoverflow_504015 :
    ∀ q : ℕ, q.Prime → ∃ p : ℕ, p.Prime ∧ q < p ∧ orderOf (q : ZMod p) = p - 1 := by
  sorry

end Mathoverflow504015
