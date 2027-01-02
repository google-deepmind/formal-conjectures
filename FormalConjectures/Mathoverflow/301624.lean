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
# Mathoverflow 301624: Mersenne numbers as quadratic nonresidues

A Mersenne number is $M_q=2^q-1$ with $q$ prime. Zhi-Wei Sun asked whether every prime
$p>3$ has a Mersenne number that is a quadratic nonresidue modulo $p$. This would follow
from his stronger conjecture that every such $p$ has a primitive root $M_q$ with
$q<p/2$ prime.

*References:*
- [mathoverflow/301624](https://mathoverflow.net/questions/301624).
- Asked by [*Zhi-Wei Sun*](https://mathoverflow.net/users/124654/zhi-wei-sun).
- [OEIS A236966](https://oeis.org/A236966).
- [Z.-W. Sun, New observations on primitive roots modulo primes](https://arxiv.org/abs/1405.0290).
-/

@[expose] public section

namespace Mathoverflow301624

/-- For every prime $p>3$, is there a prime $q$ such that $2^q-1$ is not a square
modulo $p$? -/
@[category research open, question, AMS 11]
theorem mathoverflow_301624 :
    ∀ p : ℕ, p.Prime → 3 < p → ∃ q : ℕ, q.Prime ∧
      ¬ IsSquare (mersenne q : ZMod p) := by
  sorry

end Mathoverflow301624
